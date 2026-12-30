
import asyncio
from collections import deque
from contextlib import asynccontextmanager
import contextvars
import csv
from datetime import datetime, timedelta, time as dt_time
import gzip
import hashlib
import hmac
import io
import json
import math
import os
import re
import secrets
import sqlite3
import tempfile
import threading
import time
from typing import Any, Deque, Dict, List, Optional, Set, Tuple
from urllib.parse import quote, unquote, urlencode, urlparse
from zoneinfo import ZoneInfo

from dotenv import load_dotenv
from fastapi import Body, FastAPI, Header, HTTPException, Query, Request, WebSocket, WebSocketDisconnect
from fastapi.middleware.cors import CORSMiddleware
from fastapi.responses import JSONResponse, RedirectResponse
import httpx
from pydantic import BaseModel, Field

try:
    import yfinance as yf
except Exception:
    yf = None

load_dotenv()

IST = ZoneInfo("Asia/Kolkata")
MARKET_OPEN_TIME = dt_time(9, 15)
MARKET_CLOSE_TIME = dt_time(15, 30)
BHAVCOPY_WINDOW_START = dt_time(19, 0)
BHAVCOPY_WINDOW_END = dt_time(9, 15)

_BHAVCOPY_SPOT_CACHE: Dict[str, Tuple[float, str, float]] = {}
_BHAVCOPY_OHLC_CACHE: Dict[str, Tuple[Dict[str, Any], float]] = {}
_BHAVCOPY_DOWNLOADED_DATES: Dict[str, float] = {}
_BHAVCOPY_FETCH_LOCK = asyncio.Lock()
_LAST_FREE_SPOT_CACHE: Dict[str, Tuple[float, str, float]] = {}
_FO_BHAVCOPY_CACHE: Dict[Tuple[str, str, str, float], Dict[str, Any]] = {}
_FO_BHAVCOPY_LOADED_DATES: Set[str] = set()
_FO_BHAVCOPY_ACTIVE_DATE: Optional[str] = None
_FO_BHAVCOPY_LAST_CHECK_MONO: float = 0.0
_FO_BHAVCOPY_RECHECK_INTERVAL_SEC: float = 180.0
_FO_BHAVCOPY_LOCK = asyncio.Lock()

_INDIA_VIX_KEY = "NSE_INDEX|India VIX"


def _resolve_iv_history_file() -> str:
    env_path = os.getenv("IV_HISTORY_FILE", "").strip()
    if env_path:
        return os.path.abspath(env_path)
    try:
        file_ref = globals().get("__file__")
        base_dir = os.path.dirname(os.path.abspath(file_ref)) if file_ref else os.path.abspath(os.getcwd())
    except Exception:
        base_dir = os.path.abspath(os.getcwd())
    if not base_dir:
        base_dir = os.path.abspath(os.getcwd())
    primary_path = os.path.join(base_dir, "iv_history.json")
    try:
        if os.access(base_dir, os.W_OK):
            return primary_path
    except Exception:
        pass
    return os.path.join(tempfile.gettempdir(), "option_chalisa_iv_history.json")


_IV_HISTORY_FILE = _resolve_iv_history_file()
_IV_HISTORY_FALLBACK_FILE = os.path.join(tempfile.gettempdir(), "option_chalisa_iv_history.json")
_IV_HISTORY_MAX_DAYS = 252
_IV_HISTORY_CACHE: Dict[str, Dict[str, float]] = {}
_IV_HISTORY_LOADED: bool = False
_IV_HISTORY_LOCK = threading.Lock()
_IVP_INSUFFICIENT_NOTICE_LOGGED: Set[str] = set()

UPSTOX_ACCESS_TOKEN = os.getenv("UPSTOX_ACCESS_TOKEN", "").strip()
UPSTOX_BASE_URL = "https://api.upstox.com/v2"
UPSTOX_V3_BASE_URL = "https://api.upstox.com/v3"
UPSTOX_OAUTH_DIALOG_URL = "https://api.upstox.com/v2/login/authorization/dialog"
UPSTOX_OAUTH_TOKEN_URL = "https://api.upstox.com/v2/login/authorization/token"
UPSTOX_NSE_CSV_GZ_URL = (
    "https://assets.upstox.com/market-quote/instruments/exchange/NSE.csv.gz"
)

_UPSTOX_TOKEN_CTX: contextvars.ContextVar[Optional[str]] = contextvars.ContextVar(
    "_UPSTOX_TOKEN_CTX", default=None
)
_UPSTOX_SESSION_INVALID_CTX: contextvars.ContextVar[bool] = contextvars.ContextVar(
    "_UPSTOX_SESSION_INVALID_CTX", default=False
)

_DEFAULT_FRONTEND_URL = "https://option-chalisa-frontend-web.vercel.app"
_DEV_ALLOWED_ORIGINS: Tuple[str, ...] = (
    "http://localhost:3000",
    "http://127.0.0.1:3000",
    "http://localhost:5173",
    "http://127.0.0.1:5173",
)


def _is_valid_http_origin(origin: str) -> bool:
    try:
        parsed = urlparse(origin.strip())
        return parsed.scheme in ("http", "https") and bool(parsed.netloc)
    except Exception:
        return False


def _resolve_frontend_url() -> str:
    raw = os.getenv("FRONTEND_URL", _DEFAULT_FRONTEND_URL).strip().rstrip("/")
    if raw and _is_valid_http_origin(raw):
        return raw
    return _DEFAULT_FRONTEND_URL


def _build_allowed_origins() -> List[str]:
    origins: List[str] = []

    def _add_origin(candidate: str) -> None:
        cleaned = candidate.strip().rstrip("/")
        if cleaned == "*":
            return
        if cleaned and _is_valid_http_origin(cleaned) and cleaned not in origins:
            origins.append(cleaned)

    _add_origin(_DEFAULT_FRONTEND_URL)
    _add_origin(_resolve_frontend_url())

    raw_env = os.getenv("ALLOWED_ORIGINS", "").strip()
    if raw_env:
        parts = [p.strip() for p in raw_env.split(",") if p.strip()]
        if "*" in parts:
            print("[CORS_SECURITY_WARN] Wildcard '*' ignored in ALLOWED_ORIGINS; using explicit origin allowlist.")
        for item in parts:
            _add_origin(item)

    env_mode = os.getenv("ENVIRONMENT", "").strip().lower()
    if env_mode not in ("prod", "production"):
        for dev_origin in _DEV_ALLOWED_ORIGINS:
            _add_origin(dev_origin)

    return origins or [_DEFAULT_FRONTEND_URL]


ALLOWED_ORIGINS: List[str] = _build_allowed_origins()

_SESSION_SIGNING_SECRET: bytes = (
    os.getenv("SESSION_SIGNING_SECRET", "").strip().encode("utf-8")
    or secrets.token_bytes(32)
)
_SESSION_COOKIE_NAME = "oc_session"
_SESSION_TTL_SEC = 12 * 3600.0
_EXCHANGE_CODE_TTL_SEC = 120.0
_MAX_SESSIONS = 100_000
_MAX_EXCHANGE_CODES = 50_000
_MAX_RATE_LIMIT_BUCKETS = 100_000
# Process-local in-memory state: Render must run with 1 Uvicorn worker unless moved to Redis.
_SESSION_STORE: Dict[str, Dict[str, Any]] = {}
_AUTH_EXCHANGE_CODES: Dict[str, Dict[str, Any]] = {}
_SESSION_LOCK = threading.Lock()

_RATE_LIMIT_LOCK = threading.Lock()
_RATE_LIMIT_BUCKETS: Dict[Tuple[str, str], Deque[float]] = {}
_RATE_LIMIT_WINDOW_RULES: Dict[str, Tuple[int, float]] = {
    "/api/option-chain": (60, 60.0),
    "/api/candles": (90, 60.0),
    "/api/scanner/run": (10, 60.0),
    "/api/scanner/index-aligned": (10, 60.0),
    "/api/orders/place": (20, 60.0),
    "/api/orders/live": (30, 60.0),
    "/api/auth/upstox/login": (15, 60.0),
    "/api/auth/upstox/callback": (15, 60.0),
    "/api/auth/session/exchange": (20, 60.0),
    "/api/auth/logout": (20, 60.0),
}
_CONCURRENCY_SEM_BY_LOOP: Dict[Tuple[str, int], asyncio.Semaphore] = {}

MAX_OI_ALERT_WS_CLIENTS = 200
MAX_OPTION_CHAIN_WS_CLIENTS = 200
MAX_WS_MESSAGE_BYTES = 8192
OPTION_CHAIN_CLIENTS: Set[WebSocket] = set()

_SENSITIVE_LOG_RE = re.compile(
    r"(Bearer\s+[A-Za-z0-9._\-+/=]+|(?:access_token|client_secret|session_id|token|code)=[^\s&\"']+)",
    re.IGNORECASE,
)


def _redact_sensitive_text(text: Any) -> str:
    raw = str(text or "")
    return _SENSITIVE_LOG_RE.sub("[REDACTED]", raw)


def _prune_sessions_unlocked(now_mono: float) -> None:
    # _SESSION_STORE and _AUTH_EXCHANGE_CODES use fixed TTLs so oldest/earliest-expiring
    # records sit at the head of the dict, enabling O(1)-amortized pruning at 100k scale.
    popped = 0
    while _SESSION_STORE and popped < 2048:
        head_sid, head_rec = next(iter(_SESSION_STORE.items()))
        if now_mono >= float(head_rec.get("expires_at", 0.0)):
            _SESSION_STORE.pop(head_sid, None)
            popped += 1
        else:
            break
    while len(_SESSION_STORE) >= _MAX_SESSIONS:
        oldest_sid = next(iter(_SESSION_STORE))
        _SESSION_STORE.pop(oldest_sid, None)

    popped_codes = 0
    while _AUTH_EXCHANGE_CODES and popped_codes < 2048:
        head_code, head_rec = next(iter(_AUTH_EXCHANGE_CODES.items()))
        if now_mono >= float(head_rec.get("expires_at", 0.0)):
            _AUTH_EXCHANGE_CODES.pop(head_code, None)
            popped_codes += 1
        else:
            break
    while len(_AUTH_EXCHANGE_CODES) >= _MAX_EXCHANGE_CODES:
        oldest_code = next(iter(_AUTH_EXCHANGE_CODES))
        _AUTH_EXCHANGE_CODES.pop(oldest_code, None)


def _sign_session_raw(raw_id: str) -> str:
    return hmac.new(
        _SESSION_SIGNING_SECRET, raw_id.encode("utf-8"), hashlib.sha256
    ).hexdigest()[:24]


def _verify_signed_session_id(session_id: str) -> bool:
    if not session_id or not session_id.startswith("oc_sess_") or "." not in session_id:
        return False
    body = session_id[len("oc_sess_") :]
    raw_id, sep, sig = body.partition(".")
    if not raw_id or not sep or not sig:
        return False
    expected = _sign_session_raw(raw_id)
    return hmac.compare_digest(sig, expected)


def _create_user_session(access_token: str) -> Tuple[str, int]:
    clean_tok = str(access_token or "").strip()
    raw_id = secrets.token_urlsafe(24)
    session_id = f"oc_sess_{raw_id}.{_sign_session_raw(raw_id)}"
    now_mono = time.monotonic()
    with _SESSION_LOCK:
        _prune_sessions_unlocked(now_mono)
        _SESSION_STORE[session_id] = {
            "token": clean_tok,
            "created_at": now_mono,
            "expires_at": now_mono + _SESSION_TTL_SEC,
        }
    return session_id, int(_SESSION_TTL_SEC)


def _resolve_session_token(session_id: Optional[str]) -> str:
    sid = str(session_id or "").strip()
    if not _verify_signed_session_id(sid):
        return ""
    now_mono = time.monotonic()
    with _SESSION_LOCK:
        rec = _SESSION_STORE.get(sid)
        if not rec:
            return ""
        if now_mono >= float(rec.get("expires_at", 0.0)):
            _SESSION_STORE.pop(sid, None)
            return ""
        return str(rec.get("token") or "").strip()


def _revoke_user_session(session_id: Optional[str]) -> bool:
    sid = str(session_id or "").strip()
    if not sid:
        return False
    with _SESSION_LOCK:
        return _SESSION_STORE.pop(sid, None) is not None


def _issue_exchange_code(access_token: str) -> str:
    clean_tok = str(access_token or "").strip()
    code_id = secrets.token_urlsafe(24)
    now_mono = time.monotonic()
    with _SESSION_LOCK:
        _prune_sessions_unlocked(now_mono)
        _AUTH_EXCHANGE_CODES[code_id] = {
            "token": clean_tok,
            "expires_at": now_mono + _EXCHANGE_CODE_TTL_SEC,
        }
    return code_id


def _consume_exchange_code(exchange_code: str) -> str:
    clean_code = str(exchange_code or "").strip()
    if not clean_code or len(clean_code) > 128:
        return ""
    now_mono = time.monotonic()
    with _SESSION_LOCK:
        _prune_sessions_unlocked(now_mono)
        rec = _AUTH_EXCHANGE_CODES.pop(clean_code, None)
        if not rec or now_mono >= float(rec.get("expires_at", 0.0)):
            return ""
        return str(rec.get("token") or "").strip()


def _get_endpoint_semaphore(name: str, limit: int) -> asyncio.Semaphore:
    loop = asyncio.get_running_loop()
    key = (name, id(loop))
    sem = _CONCURRENCY_SEM_BY_LOOP.get(key)
    if sem is None:
        stale_keys = [k for k in _CONCURRENCY_SEM_BY_LOOP if k[0] == name and k[1] != id(loop)]
        for sk in stale_keys:
            _CONCURRENCY_SEM_BY_LOOP.pop(sk, None)
        sem = asyncio.Semaphore(limit)
        _CONCURRENCY_SEM_BY_LOOP[key] = sem
    return sem


def _get_client_ip(request: Request) -> str:
    xff = (request.headers.get("x-forwarded-for") or "").strip()
    if xff:
        first_ip = xff.split(",")[0].strip()
        if first_ip:
            return first_ip[:64]
    x_real = (request.headers.get("x-real-ip") or "").strip()
    if x_real:
        return x_real[:64]
    if request.client and request.client.host:
        return str(request.client.host)[:64]
    return "unknown"


def _check_rate_limit(bucket: str, actor_key: str, max_requests: int, window_sec: float) -> Optional[int]:
    now_mono = time.monotonic()
    cutoff = now_mono - window_sec
    key = (bucket, actor_key)
    with _RATE_LIMIT_LOCK:
        dq = _RATE_LIMIT_BUCKETS.pop(key, None)
        if dq is None:
            dq = deque()
        while dq and dq[0] <= cutoff:
            dq.popleft()
        if len(dq) >= max_requests:
            _RATE_LIMIT_BUCKETS[key] = dq
            retry_after = max(1, int(math.ceil((dq[0] + window_sec) - now_mono)))
            return retry_after
        dq.append(now_mono)
        _RATE_LIMIT_BUCKETS[key] = dq
        while len(_RATE_LIMIT_BUCKETS) > _MAX_RATE_LIMIT_BUCKETS:
            oldest_k = next(iter(_RATE_LIMIT_BUCKETS))
            _RATE_LIMIT_BUCKETS.pop(oldest_k, None)
    return None


def _extract_request_session_or_token(
    x_upstox_token: Optional[str] = None,
    x_upstox_session: Optional[str] = None,
    authorization: Optional[str] = None,
    cookie_session: Optional[str] = None,
) -> Optional[str]:
    for cand in (x_upstox_token, x_upstox_session, authorization, cookie_session):
        if cand and str(cand).strip():
            return str(cand).strip()
    return None


def _is_sensitive_cache_path(path: str) -> bool:
    return path.startswith("/api/auth") or path in (
        "/api/option-chain",
        "/api/candles",
        "/api/scanner/run",
        "/api/scanner/index-aligned",
        "/api/expiries",
        "/api/oi-alerts",
        "/api/orders/place",
        "/api/orders/live",
        "/health",
    )


def _apply_security_headers(response: Any, path: str = "") -> None:
    response.headers["X-Content-Type-Options"] = "nosniff"
    response.headers["X-Frame-Options"] = "DENY"
    response.headers["Referrer-Policy"] = "strict-origin-when-cross-origin"
    response.headers["Permissions-Policy"] = "geolocation=(), microphone=(), camera=()"
    if _is_sensitive_cache_path(path):
        response.headers["Cache-Control"] = "no-store"
        response.headers["Pragma"] = "no-cache"


class _UpstreamHTTPException(HTTPException):
    def __init__(self, status_code: int, detail: str, raw_hint: str = ""):
        super().__init__(status_code=status_code, detail=detail)
        self.raw_hint = raw_hint


@asynccontextmanager
async def _app_lifespan(_app: FastAPI):
    await asyncio.to_thread(_load_live_order_state_from_db)

    async def _ordered_startup_warmup() -> None:
        await _preload_bhavcopy_on_startup()
        await sync_fno_stocks_from_upstox(force=True)

    warmup_task = asyncio.create_task(_ordered_startup_warmup())
    scanner_task = asyncio.create_task(background_index_oi_scanner())
    daily_cache_task = asyncio.create_task(_warmup_scanner_daily_cache())
    try:
        yield
    finally:
        for bg_task in (warmup_task, scanner_task, daily_cache_task):
            if not bg_task.done():
                bg_task.cancel()
        await asyncio.gather(
            warmup_task, scanner_task, daily_cache_task, return_exceptions=True
        )
        await close_http_client()


app = FastAPI(
    title="OPTION CHALISA Live Backend + OI Alert Engine + Scanner",
    lifespan=_app_lifespan,
)


@app.middleware("http")
async def security_and_rate_limit_middleware(request: Request, call_next: Any):
    path = request.url.path.rstrip("/") or "/"
    raw_auth_cand = _extract_request_session_or_token(
        x_upstox_token=request.headers.get("x-upstox-token"),
        x_upstox_session=request.headers.get("x-upstox-session"),
        authorization=request.headers.get("authorization"),
        cookie_session=request.cookies.get(_SESSION_COOKIE_NAME),
    )
    resolved_tok = resolve_effective_upstox_token(raw_auth_cand) if raw_auth_cand else ""
    explicit_session_rejected = bool(raw_auth_cand and not resolved_tok)
    ctx_reset = _UPSTOX_TOKEN_CTX.set(resolved_tok or None)
    invalid_ctx_reset = _UPSTOX_SESSION_INVALID_CTX.set(explicit_session_rejected)

    try:
        rule = _RATE_LIMIT_WINDOW_RULES.get(path)
        if rule is not None and request.method != "OPTIONS":
            max_reqs, window_sec = rule
            client_ip = _get_client_ip(request)
            actor_key = f"{client_ip}:{_token_fingerprint(resolved_tok)}"
            retry_after = _check_rate_limit(path, actor_key, max_reqs, window_sec)
            if retry_after is not None:
                resp_429 = JSONResponse(
                    status_code=429,
                    content={"detail": "Too many requests. Please slow down and try again shortly."},
                    headers={"Retry-After": str(retry_after)},
                )
                _apply_security_headers(resp_429, path)
                return resp_429

        response = await call_next(request)
        _apply_security_headers(response, path)
        return response
    finally:
        _UPSTOX_SESSION_INVALID_CTX.reset(invalid_ctx_reset)
        _UPSTOX_TOKEN_CTX.reset(ctx_reset)


app.add_middleware(
    CORSMiddleware,
    allow_origins=ALLOWED_ORIGINS,
    allow_credentials=True,
    allow_methods=["GET", "POST", "OPTIONS"],
    allow_headers=[
        "Accept",
        "Authorization",
        "Content-Type",
        "Idempotency-Key",
        "X-Idempotency-Key",
        "X-Upstox-Token",
        "X-Upstox-Session",
    ],
)


@app.exception_handler(Exception)
async def _unhandled_exception_handler(request: Request, exc: Exception):
    print(f"[UNHANDLED_SERVER_ERR] path={request.url.path} err_type={type(exc).__name__}")
    resp = JSONResponse(
        status_code=500,
        content={"detail": "Internal server error"},
    )
    _apply_security_headers(resp, request.url.path)
    return resp


@app.exception_handler(HTTPException)
async def _http_exception_handler(request: Request, exc: HTTPException):
    status = int(exc.status_code)
    safe_map = {
        401: "Authentication required or session expired",
        403: "Access forbidden",
        429: "Too many requests. Please try again later.",
        500: "Internal server error",
        502: "Upstream market data error",
        503: "Service temporarily unavailable",
        504: "Upstream request timed out",
    }
    detail = safe_map.get(status)
    if detail is None:
        raw_detail = str(exc.detail or "Request failed")
        if any(marker in raw_detail for marker in ("/", "\\", "Traceback", "File \"")):
            detail = "Invalid request parameters"
        else:
            detail = raw_detail[:240]
    headers = dict(getattr(exc, "headers", None) or {})
    resp = JSONResponse(status_code=status, content={"detail": detail}, headers=headers)
    _apply_security_headers(resp, request.url.path)
    return resp
async def _preload_bhavcopy_on_startup() -> None:
    try:
        now_local = datetime.now(IST) if "IST" in globals() else datetime.now()
        if not _FO_BHAVCOPY_CACHE or _is_fo_bhavcopy_stale(now_local):
            cand_dates = _fo_bhavcopy_candidate_dates(now_local)
            nse_hdrs = {
                "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36",
                "Accept": "*/*",
                "Accept-Language": "en-US,en;q=0.9",
                "Referer": "https://www.nseindia.com/",
            }
            async with httpx.AsyncClient(follow_redirects=True, timeout=10.0) as nse_client:
                await _bulk_load_nse_fo_bhavcopy(nse_client, nse_hdrs, cand_dates)
    except Exception:
        pass


FNO_INDICES: List[Dict[str, Any]] = [
    {
        "symbol": "NIFTY",
        "name": "NIFTY 50",
        "segment": "INDEX",
        "instrument_key": "NSE_INDEX|Nifty 50",
        "lot_size": 65,
        "strike_step": 50,
    },
    {
        "symbol": "BANKNIFTY",
        "name": "NIFTY BANK",
        "segment": "INDEX",
        "instrument_key": "NSE_INDEX|Nifty Bank",
        "lot_size": 30,
        "strike_step": 100,
    },
    {
        "symbol": "FINNIFTY",
        "name": "NIFTY FIN SERVICE",
        "segment": "INDEX",
        "instrument_key": "NSE_INDEX|Nifty Fin Service",
        "lot_size": 65,
        "strike_step": 50,
    },
    {
        "symbol": "MIDCPNIFTY",
        "name": "NIFTY MID SELECT",
        "segment": "INDEX",
        "instrument_key": "NSE_INDEX|NIFTY MID SELECT",
        "lot_size": 120,
        "strike_step": 25,
    },
    {
        "symbol": "NIFTYNXT50",
        "name": "NIFTY NEXT 50",
        "segment": "INDEX",
        "instrument_key": "NSE_INDEX|Nifty Next 50",
        "lot_size": 25,
        "strike_step": 100,
    },
    {
        "symbol": "SENSEX",
        "name": "BSE SENSEX",
        "segment": "INDEX",
        "instrument_key": "BSE_INDEX|SENSEX",
        "lot_size": 20,
        "strike_step": 100,
    },
]

# Safety-net seed only used if NSE.csv.gz sync has not succeeded yet
SEED_FNO_STOCKS: List[Dict[str, Any]] = [
    {
        "symbol": "RELIANCE",
        "name": "Reliance Industries",
        "segment": "STOCK",
        "instrument_key": "NSE_EQ|INE002A01018",
        "lot_size": 500,
        "strike_step": 10,
    },
    {
        "symbol": "HDFCBANK",
        "name": "HDFC Bank",
        "segment": "STOCK",
        "instrument_key": "NSE_EQ|INE040A01034",
        "lot_size": 550,
        "strike_step": 10,
    },
    {
        "symbol": "ICICIBANK",
        "name": "ICICI Bank",
        "segment": "STOCK",
        "instrument_key": "NSE_EQ|INE090A01021",
        "lot_size": 700,
        "strike_step": 10,
    },
    {
        "symbol": "INFY",
        "name": "Infosys",
        "segment": "STOCK",
        "instrument_key": "NSE_EQ|INE009A01021",
        "lot_size": 400,
        "strike_step": 20,
    },
    {
        "symbol": "TCS",
        "name": "Tata Consultancy Services",
        "segment": "STOCK",
        "instrument_key": "NSE_EQ|INE467B01029",
        "lot_size": 175,
        "strike_step": 25,
    },
    {
        "symbol": "SBIN",
        "name": "State Bank of India",
        "segment": "STOCK",
        "instrument_key": "NSE_EQ|INE062A01020",
        "lot_size": 750,
        "strike_step": 5,
    },
    {
        "symbol": "AXISBANK",
        "name": "Axis Bank",
        "segment": "STOCK",
        "instrument_key": "NSE_EQ|INE238A01034",
        "lot_size": 625,
        "strike_step": 10,
    },
    {
        "symbol": "KOTAKBANK",
        "name": "Kotak Mahindra Bank",
        "segment": "STOCK",
        "instrument_key": "NSE_EQ|INE237A01028",
        "lot_size": 400,
        "strike_step": 20,
    },
    {
        "symbol": "LT",
        "name": "Larsen & Toubro",
        "segment": "STOCK",
        "instrument_key": "NSE_EQ|INE018A01030",
        "lot_size": 175,
        "strike_step": 25,
    },
    {
        "symbol": "ITC",
        "name": "ITC Limited",
        "segment": "STOCK",
        "instrument_key": "NSE_EQ|INE154A01025",
        "lot_size": 1600,
        "strike_step": 2.5,
    },
    {
        "symbol": "BHARTIARTL",
        "name": "Bharti Airtel",
        "segment": "STOCK",
        "instrument_key": "NSE_EQ|INE397D01024",
        "lot_size": 475,
        "strike_step": 10,
    },
    {
        "symbol": "BAJFINANCE",
        "name": "Bajaj Finance",
        "segment": "STOCK",
        "instrument_key": "NSE_EQ|INE296A01024",
        "lot_size": 125,
        "strike_step": 50,
    },
    {
        "symbol": "TATAMOTORS",
        "name": "Tata Motors",
        "segment": "STOCK",
        "instrument_key": "NSE_EQ|INE155A01022",
        "lot_size": 550,
        "strike_step": 10,
    },
    {
        "symbol": "TATASTEEL",
        "name": "Tata Steel",
        "segment": "STOCK",
        "instrument_key": "NSE_EQ|INE081A01020",
        "lot_size": 5500,
        "strike_step": 2.5,
    },
    {
        "symbol": "SUNPHARMA",
        "name": "Sun Pharma",
        "segment": "STOCK",
        "instrument_key": "NSE_EQ|INE044A01036",
        "lot_size": 350,
        "strike_step": 10,
    },
    {
        "symbol": "MARUTI",
        "name": "Maruti Suzuki",
        "segment": "STOCK",
        "instrument_key": "NSE_EQ|INE585B01010",
        "lot_size": 50,
        "strike_step": 100,
    },
    {
        "symbol": "M&M",
        "name": "Mahindra & Mahindra",
        "segment": "STOCK",
        "instrument_key": "NSE_EQ|INE101A01026",
        "lot_size": 200,
        "strike_step": 25,
    },
    {
        "symbol": "NTPC",
        "name": "NTPC",
        "segment": "STOCK",
        "instrument_key": "NSE_EQ|INE733E01010",
        "lot_size": 1500,
        "strike_step": 5,
    },
    {
        "symbol": "POWERGRID",
        "name": "Power Grid",
        "segment": "STOCK",
        "instrument_key": "NSE_EQ|INE752E01010",
        "lot_size": 1900,
        "strike_step": 2.5,
    },
    {
        "symbol": "ONGC",
        "name": "ONGC",
        "segment": "STOCK",
        "instrument_key": "NSE_EQ|INE213A01029",
        "lot_size": 1925,
        "strike_step": 2.5,
    },
    {
        "symbol": "ADANIENT",
        "name": "Adani Enterprises",
        "segment": "STOCK",
        "instrument_key": "NSE_EQ|INE423A01024",
        "lot_size": 300,
        "strike_step": 25,
    },
    {
        "symbol": "ADANIPORTS",
        "name": "Adani Ports",
        "segment": "STOCK",
        "instrument_key": "NSE_EQ|INE742F01042",
        "lot_size": 400,
        "strike_step": 10,
    },
    {
        "symbol": "HCLTECH",
        "name": "HCL Technologies",
        "segment": "STOCK",
        "instrument_key": "NSE_EQ|INE860A01027",
        "lot_size": 350,
        "strike_step": 20,
    },
    {
        "symbol": "WIPRO",
        "name": "Wipro",
        "segment": "STOCK",
        "instrument_key": "NSE_EQ|INE075A01022",
        "lot_size": 1500,
        "strike_step": 5,
    },
    {
        "symbol": "TITAN",
        "name": "Titan Company",
        "segment": "STOCK",
        "instrument_key": "NSE_EQ|INE280A01028",
        "lot_size": 175,
        "strike_step": 25,
    },
    {
        "symbol": "ASIANPAINT",
        "name": "Asian Paints",
        "segment": "STOCK",
        "instrument_key": "NSE_EQ|INE021A01026",
        "lot_size": 200,
        "strike_step": 25,
    },
    {
        "symbol": "ULTRACEMCO",
        "name": "UltraTech Cement",
        "segment": "STOCK",
        "instrument_key": "NSE_EQ|INE481G01011",
        "lot_size": 50,
        "strike_step": 100,
    },
    {
        "symbol": "JSWSTEEL",
        "name": "JSW Steel",
        "segment": "STOCK",
        "instrument_key": "NSE_EQ|INE019A01038",
        "lot_size": 675,
        "strike_step": 10,
    },
    {
        "symbol": "HINDALCO",
        "name": "Hindalco",
        "segment": "STOCK",
        "instrument_key": "NSE_EQ|INE038A01020",
        "lot_size": 700,
        "strike_step": 5,
    },
    {
        "symbol": "TRENT",
        "name": "Trent",
        "segment": "STOCK",
        "instrument_key": "NSE_EQ|INE849A01020",
        "lot_size": 100,
        "strike_step": 50,
    },
    {
        "symbol": "BEL",
        "name": "Bharat Electronics",
        "segment": "STOCK",
        "instrument_key": "NSE_EQ|INE263A01024",
        "lot_size": 1425,
        "strike_step": 5,
    },
    {
        "symbol": "HAL",
        "name": "Hindustan Aeronautics",
        "segment": "STOCK",
        "instrument_key": "NSE_EQ|INE066F01020",
        "lot_size": 150,
        "strike_step": 50,
    },
]

FNO_STOCKS: List[Dict[str, Any]] = [dict(x) for x in SEED_FNO_STOCKS]
SYMBOL_MAP: Dict[str, Dict[str, Any]] = {
    item["symbol"]: item for item in (FNO_INDICES + FNO_STOCKS)
}
INDIA_VIX_META: Dict[str, Any] = {
    "symbol": "INDIAVIX",
    "name": "INDIA VIX",
    "segment": "INDEX",
    "instrument_key": _INDIA_VIX_KEY,
    "lot_size": 1,
    "strike_step": 1,
}
SPECIAL_INDEX_MAP: Dict[str, Dict[str, Any]] = {
    "INDIAVIX": INDIA_VIX_META,
    "INDIA VIX": INDIA_VIX_META,
    "NSE_INDEX|INDIA VIX": INDIA_VIX_META,
    "NSE_INDEX:INDIA VIX": INDIA_VIX_META,
    "^INDIAVIX": INDIA_VIX_META,
}
FO_SYMBOL_KEY_MAP: Dict[str, str] = {}
_FNO_SYNC_LOCK = asyncio.Lock()
_FNO_LAST_SYNC_TS = 0.0
_FNO_SYNC_SUCCESS = False
_FNO_SYNC_INTERVAL_SEC = 6 * 3600.0

# --- Shared Pooled HTTP Client ---
_SHARED_CLIENT: Optional[httpx.AsyncClient] = None
_CLIENT_LOCK = asyncio.Lock()

# --- OI Drop Alert Engine State ---
MIN_OI_DROP_DEFAULT = 100_000
MAX_OI_DROP_DEFAULT = 10_000_000
OI_HISTORY: Deque[Dict[str, Any]] = deque(maxlen=250)
LAST_TICK_OI: Dict[str, float] = {}
ALERT_COOLDOWN: Dict[str, datetime] = {}
ALERT_CLIENTS: Set[WebSocket] = set()

# --- Scanner & Candle Cache + Upstox Rate Limit Guard ---
SCANNER_CACHE: Dict[Tuple[str, str, str], Tuple[float, List[Dict[str, Any]]]] = {}
SCANNER_CACHE_TTL_SEC = 120.0
SCANNER_CONCURRENCY = 8
SCANNER_BATCH_SIZE = 20
SCANNER_RUN_TIMEOUT_SEC = 45.0
SCANNER_MAX_CONCURRENT_RUNS = max(
    4, min(24, int(os.getenv("SCANNER_MAX_CONCURRENT_RUNS", "12") or 12))
)
SCANNER_QUEUE_TIMEOUT_SEC = 3.0
_MAX_SCANNER_INFLIGHT = 256
_SCANNER_INFLIGHT_BY_LOOP: Dict[int, Dict[str, asyncio.Future]] = {}
_ACTIVE_SCANNER_RUNS = 0

CANDLE_CACHE: Dict[str, Tuple[float, List[Dict[str, Any]]]] = {}
CANDLE_API_RESPONSE_CACHE: Dict[str, Tuple[float, Dict[str, Any]]] = {}
_CANDLE_INFLIGHT: Dict[str, asyncio.Future] = {}
FREE_CANDLE_CACHE: Dict[str, Tuple[float, List[Dict[str, Any]]]] = {}
FREE_SCANNER_CACHE: Dict[Tuple[str, str], Tuple[float, List[Dict[str, Any]]]] = {}
_FREE_CANDLE_INFLIGHT: Dict[str, asyncio.Future] = {}
MAX_CANDLE_CACHE_ENTRIES = 4000
MAX_CANDLE_API_RESPONSE_CACHE_ENTRIES = 3000
MAX_FREE_CANDLE_CACHE_ENTRIES = 1500
MAX_SCANNER_CACHE_ENTRIES = 4000
MAX_FREE_SCANNER_CACHE_ENTRIES = 1500

# =====================================================================
# Persistent SQLite Historical Candle Cache (Parameterized Queries)
# =====================================================================

_INTRADAY_TARGET_LOOKBACK_DAYS = 1825   # 5 years
_HIGHER_TF_TARGET_LOOKBACK_DAYS = 5475  # 15 years
_MAX_HIST_CHUNKS_PER_REQ = max(
    4, min(80, int(os.getenv("MAX_HIST_CHUNKS_PER_REQ", "24") or 24))
)


def _resolve_candle_cache_db_path() -> str:
    env_path = os.getenv("CANDLE_CACHE_DB_PATH", "").strip()
    if env_path:
        return os.path.abspath(env_path)
    try:
        file_ref = globals().get("__file__")
        base_dir = (
            os.path.dirname(os.path.abspath(file_ref))
            if file_ref
            else os.path.abspath(os.getcwd())
        )
    except Exception:
        base_dir = os.path.abspath(os.getcwd())
    if not base_dir:
        base_dir = os.path.abspath(os.getcwd())
    primary_path = os.path.join(base_dir, "candle_cache.sqlite3")
    try:
        if os.access(base_dir, os.W_OK):
            return primary_path
    except Exception:
        pass
    return os.path.join(tempfile.gettempdir(), "option_chalisa_candle_cache.sqlite3")


_CANDLE_CACHE_DB_PATH = _resolve_candle_cache_db_path()
_CANDLE_DB_LOCK = threading.Lock()
_CANDLE_DB_INITIALIZED = False


def _get_candle_db_conn() -> sqlite3.Connection:
    global _CANDLE_DB_INITIALIZED
    conn = sqlite3.connect(_CANDLE_CACHE_DB_PATH, timeout=10.0)
    conn.execute("PRAGMA journal_mode=WAL")
    conn.execute("PRAGMA synchronous=NORMAL")
    if not _CANDLE_DB_INITIALIZED:
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS candles (
                cache_key TEXT NOT NULL,
                time_key TEXT NOT NULL,
                sort_ts INTEGER NOT NULL,
                open REAL NOT NULL,
                high REAL NOT NULL,
                low REAL NOT NULL,
                close REAL NOT NULL,
                volume INTEGER NOT NULL DEFAULT 0,
                oi INTEGER NOT NULL DEFAULT 0,
                source TEXT NOT NULL DEFAULT '',
                PRIMARY KEY (cache_key, time_key)
            )
            """
        )
        conn.execute(
            "CREATE INDEX IF NOT EXISTS idx_candles_key_ts ON candles (cache_key, sort_ts)"
        )
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS candle_meta (
                cache_key TEXT PRIMARY KEY,
                updated_at REAL NOT NULL,
                oldest_time TEXT,
                newest_time TEXT,
                history_capped INTEGER NOT NULL DEFAULT 0,
                source TEXT NOT NULL DEFAULT ''
            )
            """
        )
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS live_order_idempotency (
                token_fp TEXT NOT NULL,
                idem_key TEXT NOT NULL,
                status TEXT NOT NULL,
                updated_at REAL NOT NULL,
                response_json TEXT,
                PRIMARY KEY (token_fp, idem_key)
            )
            """
        )
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS live_order_history (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                token_fp TEXT NOT NULL,
                idem_key TEXT NOT NULL,
                created_at REAL NOT NULL,
                record_json TEXT NOT NULL
            )
            """
        )
        conn.execute(
            "CREATE INDEX IF NOT EXISTS idx_live_order_history_fp ON live_order_history (token_fp, id DESC)"
        )
        conn.commit()
        _CANDLE_DB_INITIALIZED = True
    return conn


def _candle_time_to_sort_ts(time_val: Any) -> int:
    if isinstance(time_val, (int, float)):
        return int(time_val)
    raw = str(time_val or "").strip()
    if not raw:
        return 0
    if raw.isdigit():
        return int(raw)
    try:
        if len(raw) == 10 and raw[4] == "-" and raw[7] == "-":
            dt = datetime.strptime(raw, "%Y-%m-%d").replace(tzinfo=IST)
            return int(dt.timestamp())
        dt = datetime.fromisoformat(raw)
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=IST)
        return int(dt.timestamp())
    except Exception:
        return 0


def _merge_candle_bars(
    existing: List[Dict[str, Any]], incoming: List[Dict[str, Any]]
) -> List[Dict[str, Any]]:
    by_key: Dict[str, Tuple[int, Dict[str, Any]]] = {}
    for src_list in (existing, incoming):
        for bar in src_list or []:
            if not isinstance(bar, dict) or "time" not in bar:
                continue
            t_key = str(bar["time"])
            by_key[t_key] = (_candle_time_to_sort_ts(bar["time"]), dict(bar))
    merged = sorted(by_key.values(), key=lambda item: item[0])
    return [item[1] for item in merged]


def _disk_cache_save_candles(
    cache_key: str,
    candles: List[Dict[str, Any]],
    source: str = "",
    history_capped: bool = False,
) -> None:
    if not cache_key or not candles:
        return
    clean_rows: List[Tuple[Any, ...]] = []
    oldest_t: Optional[str] = None
    newest_t: Optional[str] = None
    oldest_ts: Optional[int] = None
    newest_ts: Optional[int] = None

    for bar in candles:
        if not isinstance(bar, dict) or "time" not in bar:
            continue
        t_key = str(bar["time"])
        s_ts = _candle_time_to_sort_ts(bar["time"])
        try:
            o_v = float(bar["open"])
            h_v = float(bar["high"])
            l_v = float(bar["low"])
            c_v = float(bar["close"])
            if any(math.isnan(x) or math.isinf(x) for x in (o_v, h_v, l_v, c_v)):
                continue
            v_v = int(bar.get("volume") or 0)
            oi_v = int(bar.get("oi") or 0)
        except Exception:
            continue
        clean_rows.append((cache_key, t_key, s_ts, o_v, h_v, l_v, c_v, v_v, oi_v, source))
        if oldest_ts is None or s_ts < oldest_ts:
            oldest_ts = s_ts
            oldest_t = t_key
        if newest_ts is None or s_ts > newest_ts:
            newest_ts = s_ts
            newest_t = t_key

    if not clean_rows:
        return

    try:
        with _CANDLE_DB_LOCK:
            conn = _get_candle_db_conn()
            try:
                conn.executemany(
                    """
                    INSERT OR REPLACE INTO candles
                    (cache_key, time_key, sort_ts, open, high, low, close, volume, oi, source)
                    VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                    """,
                    clean_rows,
                )
                row_meta = conn.execute(
                    "SELECT oldest_time, newest_time, history_capped FROM candle_meta WHERE cache_key = ?",
                    (cache_key,),
                ).fetchone()
                if row_meta:
                    prev_old, prev_new, prev_capped = row_meta
                    if prev_old and (oldest_t is None or _candle_time_to_sort_ts(prev_old) < _candle_time_to_sort_ts(oldest_t)):
                        oldest_t = prev_old
                    if prev_new and (newest_t is None or _candle_time_to_sort_ts(prev_new) > _candle_time_to_sort_ts(newest_t)):
                        newest_t = prev_new
                    capped_int = 1 if (history_capped or bool(prev_capped)) else 0
                else:
                    capped_int = 1 if history_capped else 0

                conn.execute(
                    """
                    INSERT OR REPLACE INTO candle_meta
                    (cache_key, updated_at, oldest_time, newest_time, history_capped, source)
                    VALUES (?, ?, ?, ?, ?, ?)
                    """,
                    (cache_key, time.time(), oldest_t, newest_t, capped_int, source),
                )
                conn.commit()
            finally:
                conn.close()
    except Exception as exc:
        print(f"[CANDLE_DB_SAVE_ERR] key={cache_key} err={repr(exc)}")


def _disk_cache_load_candles(
    cache_key: str,
) -> Tuple[List[Dict[str, Any]], Dict[str, Any]]:
    if not cache_key:
        return [], {}
    try:
        with _CANDLE_DB_LOCK:
            conn = _get_candle_db_conn()
            try:
                meta_row = conn.execute(
                    "SELECT updated_at, oldest_time, newest_time, history_capped, source FROM candle_meta WHERE cache_key = ?",
                    (cache_key,),
                ).fetchone()
                rows = conn.execute(
                    """
                    SELECT time_key, sort_ts, open, high, low, close, volume, oi
                    FROM candles
                    WHERE cache_key = ?
                    ORDER BY sort_ts ASC
                    """,
                    (cache_key,),
                ).fetchall()
            finally:
                conn.close()
        bars: List[Dict[str, Any]] = []
        for t_key, _s_ts, o_v, h_v, l_v, c_v, v_v, oi_v in rows:
            t_out: Any = int(t_key) if str(t_key).isdigit() else str(t_key)
            bars.append(
                {
                    "time": t_out,
                    "open": float(o_v),
                    "high": float(h_v),
                    "low": float(l_v),
                    "close": float(c_v),
                    "volume": int(v_v or 0),
                    "oi": int(oi_v or 0),
                }
            )
        meta: Dict[str, Any] = {}
        if meta_row:
            meta = {
                "updated_at": float(meta_row[0] or 0.0),
                "oldest_time": meta_row[1],
                "newest_time": meta_row[2],
                "history_capped": bool(meta_row[3]),
                "source": str(meta_row[4] or ""),
            }
        return bars, meta
    except Exception as exc:
        print(f"[CANDLE_DB_LOAD_ERR] key={cache_key} err={repr(exc)}")
        return [], {}


def _target_lookback_days_for_interval(norm_iv: str) -> int:
    if norm_iv in ("1D", "1W", "1M"):
        return _HIGHER_TF_TARGET_LOOKBACK_DAYS
    if norm_iv in ("5m", "15m", "30m", "1H", "2H", "4H"):
        return _INTRADAY_TARGET_LOOKBACK_DAYS
    if norm_iv == "3m":
        return 30
    return 10

UPSTOX_GLOBAL_CONCURRENCY = 6
WARMUP_CONCURRENCY = 2
_UPSTOX_MIN_GAP_SEC = 0.05
_UPSTOX_RATE_LIMIT_BACKOFFS = (1.5, 3.0, 6.0)
_UPSTOX_LAST_REQ_TS = 0.0
_UPSTOX_COOLDOWN_UNTIL = 0.0
_UPSTOX_SYNC_PRIMITIVES: Dict[int, Tuple[asyncio.Semaphore, asyncio.Lock]] = {}
_YFINANCE_SEMAPHORE_BY_LOOP: Dict[int, asyncio.Semaphore] = {}


def _consume_future_exception(fut: asyncio.Future) -> None:
    if not fut.cancelled():
        try:
            fut.exception()
        except Exception:
            pass


def _get_scanner_inflight_map() -> Dict[str, asyncio.Future]:
    loop = asyncio.get_running_loop()
    loop_id = id(loop)
    inflight_map = _SCANNER_INFLIGHT_BY_LOOP.get(loop_id)
    if inflight_map is None:
        _SCANNER_INFLIGHT_BY_LOOP.clear()
        inflight_map = {}
        _SCANNER_INFLIGHT_BY_LOOP[loop_id] = inflight_map
    return inflight_map


def _get_upstox_rate_guards() -> Tuple[asyncio.Semaphore, asyncio.Lock]:
    loop = asyncio.get_running_loop()
    loop_id = id(loop)
    pair = _UPSTOX_SYNC_PRIMITIVES.get(loop_id)
    if pair is None:
        pair = (asyncio.Semaphore(UPSTOX_GLOBAL_CONCURRENCY), asyncio.Lock())
        _UPSTOX_SYNC_PRIMITIVES.clear()
        _UPSTOX_SYNC_PRIMITIVES[loop_id] = pair
    return pair


def _get_candle_cache_ttl(norm_iv: str) -> float:
    if norm_iv in ("1m", "3m"):
        return 60.0
    if norm_iv in ("5m", "15m", "30m", "1H", "2H", "4H"):
        return 120.0
    if norm_iv == "1D":
        return 600.0
    if norm_iv in ("1W", "1M"):
        return 900.0
    return 120.0


def _prune_cache_if_needed(
    cache_dict: Dict[Any, Tuple[float, Any]],
    ttl_default: float = 120.0,
    max_entries: int = MAX_CANDLE_CACHE_ENTRIES,
) -> None:
    if not cache_dict:
        return
    now_ts = time.monotonic()
    # O(1) lazy eviction of expired entries at the head on every write
    head_swept = 0
    while cache_dict and head_swept < 16:
        first_k, (first_ts, _) = next(iter(cache_dict.items()))
        if (now_ts - first_ts) > ttl_default:
            cache_dict.pop(first_k, None)
            head_swept += 1
        else:
            break

    if len(cache_dict) <= max_entries:
        return

    expired = [k for k, (ts, _) in cache_dict.items() if (now_ts - ts) > ttl_default]
    for k in expired:
        cache_dict.pop(k, None)
    while len(cache_dict) > max_entries:
        oldest_k = next(iter(cache_dict))
        cache_dict.pop(oldest_k, None)


def _set_bounded_cache(
    cache_dict: Dict[Any, Tuple[float, Any]],
    key: Any,
    ts: float,
    value: Any,
    ttl_default: float = 120.0,
    max_entries: int = MAX_CANDLE_CACHE_ENTRIES,
) -> None:
    cache_dict.pop(key, None)
    cache_dict[key] = (ts, value)
    _prune_cache_if_needed(cache_dict, ttl_default=ttl_default, max_entries=max_entries)


async def get_http_client() -> httpx.AsyncClient:
    global _SHARED_CLIENT
    if _SHARED_CLIENT is not None and not _SHARED_CLIENT.is_closed:
        return _SHARED_CLIENT
    async with _CLIENT_LOCK:
        if _SHARED_CLIENT is None or _SHARED_CLIENT.is_closed:
            limits = httpx.Limits(
                max_connections=30,
                max_keepalive_connections=20,
                keepalive_expiry=30.0,
            )
            timeout = httpx.Timeout(22.0, connect=6.0, read=22.0, pool=10.0)
            _SHARED_CLIENT = httpx.AsyncClient(limits=limits, timeout=timeout)
    return _SHARED_CLIENT


async def close_http_client() -> None:
    global _SHARED_CLIENT
    if _SHARED_CLIENT is not None and not _SHARED_CLIENT.is_closed:
        await _SHARED_CLIENT.aclose()
        _SHARED_CLIENT = None


_OPTION_CONTRACT_RE = re.compile(r"(?:\d(?:\.\d+)?|[\s_-])(CE|PE)$")
_DERIVATIVE_SUFFIX_RE = re.compile(
    r"(?:\d{2,4}(?:JAN|FEB|MAR|APR|MAY|JUN|JUL|AUG|SEP|OCT|NOV|DEC).*|"
    r"\d{2}[OND1-9]\d{2}\d+(?:\.\d+)?(?:CE|PE)$|\d+(?:\.\d+)?(?:CE|PE)$|FUT(?:STK|IDX)?$)"
)
_CLEAN_EQUITY_SYMBOL_RE = re.compile(
    r"^(?=.*[A-Z])[A-Z0-9](?:[A-Z0-9&-]{0,18}[A-Z0-9])?$"
)


def _rebuild_symbol_map() -> None:
    global SYMBOL_MAP
    SYMBOL_MAP = {item["symbol"]: item for item in (FNO_INDICES + FNO_STOCKS)}


def _is_clean_equity_ticker(sym: str, index_names: Set[str]) -> bool:
    if not sym or sym in index_names:
        return False
    if " " in sym or "\t" in sym:
        return False
    if not _CLEAN_EQUITY_SYMBOL_RE.match(sym):
        return False
    if _OPTION_CONTRACT_RE.search(sym):
        return False
    if _DERIVATIVE_SUFFIX_RE.search(sym):
        return False
    return True


def _clean_underlying_candidate(raw: str, index_names: Set[str]) -> str:
    val = str(raw or "").strip().upper()
    if not val:
        return ""
    if " " in val:
        val = val.split()[0].strip()
    m = re.match(
        r"^([A-Z0-9&-]+?)(?:[\s_-]*(?:\d{2,4}(?:JAN|FEB|MAR|APR|MAY|JUN|JUL|AUG|SEP|OCT|NOV|DEC).*|"
        r"\d{4}-.*|\d{2}[OND1-9]\d{2}\d+(?:\.\d+)?(?:CE|PE)$|\d+(?:\.\d+)?(?:CE|PE)$|FUT(?:STK|IDX)?$))",
        val,
    )
    cand = (m.group(1) if m else val).strip(" -_")
    return cand if _is_clean_equity_ticker(cand, index_names) else ""


def _extract_underlying_symbol(row: Dict[str, Any], index_names: Set[str]) -> str:
    for field in ("underlying_symbol", "asset_symbol", "symbol"):
        raw = str(row.get(field) or "").strip().upper()
        if raw in index_names:
            return ""
        cand = _clean_underlying_candidate(raw, index_names)
        if cand:
            return cand

    tsym = str(row.get("tradingsymbol") or "").strip().upper()
    if tsym:
        first_tok = tsym.split()[0] if " " in tsym else tsym
        if first_tok in index_names:
            return ""
        cand = _clean_underlying_candidate(tsym, index_names)
        if cand:
            return cand

    name = str(row.get("name") or "").strip().upper()
    if name and " " not in name and name not in index_names:
        cand = _clean_underlying_candidate(name, index_names)
        if cand:
            return cand
    return ""


async def sync_fno_stocks_from_upstox(force: bool = False) -> None:
    """Dynamically syncs active NSE F&O stocks from Upstox NSE.csv.gz."""
    global FNO_STOCKS, FO_SYMBOL_KEY_MAP, _FNO_LAST_SYNC_TS, _FNO_SYNC_SUCCESS
    now_ts = time.monotonic()
    if (
        not force
        and _FNO_SYNC_SUCCESS
        and (now_ts - _FNO_LAST_SYNC_TS) < _FNO_SYNC_INTERVAL_SEC
    ):
        return

    async with _FNO_SYNC_LOCK:
        now_ts = time.monotonic()
        if (
            not force
            and _FNO_SYNC_SUCCESS
            and (now_ts - _FNO_LAST_SYNC_TS) < _FNO_SYNC_INTERVAL_SEC
        ):
            return

        try:
            client = await get_http_client()
            resp = await client.get(UPSTOX_NSE_CSV_GZ_URL, timeout=30.0)
            resp.raise_for_status()

            raw_bytes = gzip.decompress(resp.content)
            text_stream = io.StringIO(raw_bytes.decode("utf-8", errors="replace"))
            reader = csv.DictReader(text_stream)

            index_names: Set[str] = {x["symbol"].upper() for x in FNO_INDICES} | {
                "NIFTY",
                "NIFTY50",
                "NIFTY 50",
                "BANKNIFTY",
                "NIFTYBANK",
                "FINNIFTY",
                "CNXFINANCE",
                "MIDCPNIFTY",
                "NIFTYMIDCAP",
                "NIFTYNXT50",
                "NIFTYNEXT50",
                "SENSEX",
                "SENSEX50",
                "BANKEX",
                "NIFTYIT",
                "INDIAVIX",
                "INDIA VIX",
            }

            fno_candidate_lots: Dict[str, int] = {}
            fno_fut_lots: Dict[str, int] = {}
            eq_key_map: Dict[str, str] = {}
            eq_name_map: Dict[str, str] = {}
            next_fo_key_map: Dict[str, str] = {}

            for row in reader:
                exch = str(row.get("exchange") or "").strip().upper()
                seg = str(row.get("segment") or "").strip().upper()
                inst_type = str(row.get("instrument_type") or "").strip().upper()
                opt_type = str(row.get("option_type") or "").strip().upper()
                ikey = str(row.get("instrument_key") or "").strip()
                tsym = str(row.get("tradingsymbol") or "").strip().upper()
                name = str(row.get("name") or tsym).strip()
                lot_raw = row.get("lot_size")

                if (
                    exch == "NSE_INDEX"
                    or seg == "NSE_INDEX"
                    or ikey.startswith("NSE_INDEX|")
                    or inst_type in ("INDEX", "IDX")
                ):
                    if tsym:
                        index_names.add(tsym)
                    if name:
                        index_names.add(name.upper())
                    continue

                is_eq_row = (
                    exch == "NSE_EQ"
                    or seg == "NSE_EQ"
                    or ikey.startswith("NSE_EQ|")
                ) and inst_type in ("", "EQ", "EQUITY")
                if is_eq_row and ikey.startswith("NSE_EQ|") and _is_clean_equity_ticker(tsym, index_names):
                    eq_key_map[tsym] = ikey
                    if name:
                        eq_name_map[tsym] = name

                is_fo_contract = (
                    exch == "NSE_FO"
                    or "FO" in seg
                    or ikey.startswith("NSE_FO|")
                    or inst_type in ("FUT", "OPT", "FUTSTK", "OPTSTK", "FUTIDX", "OPTIDX")
                )
                if not is_fo_contract:
                    continue

                if (
                    tsym
                    and ikey.startswith("NSE_FO|")
                    and (
                        opt_type in ("CE", "PE")
                        or inst_type in ("OPTSTK", "OPTIDX", "OPT", "CE", "PE")
                        or _OPTION_CONTRACT_RE.search(tsym)
                    )
                ):
                    next_fo_key_map[tsym] = ikey
                    compact_tsym = re.sub(r"\s+", "", tsym)
                    if compact_tsym:
                        next_fo_key_map[compact_tsym] = ikey

                # Strictly exclude index/currency/volatility derivatives from FNO_STOCKS
                if inst_type in (
                    "FUTIDX",
                    "OPTIDX",
                    "FUTIVX",
                    "OPTIVX",
                    "FUTCUR",
                    "OPTCUR",
                    "FUTIRD",
                    "OPTIRD",
                    "INDEX",
                    "IDX",
                ):
                    continue
                if inst_type and inst_type not in ("FUTSTK", "OPTSTK", "FUT", "OPT", "CE", "PE"):
                    continue

                underlying = _extract_underlying_symbol(row, index_names)
                if not underlying:
                    continue

                if underlying not in fno_candidate_lots:
                    fno_candidate_lots[underlying] = 0
                try:
                    lot_val = int(float(lot_raw)) if lot_raw else 0
                except Exception:
                    lot_val = 0

                if lot_val > 0:
                    if inst_type in ("FUTSTK", "FUT") and underlying not in fno_fut_lots:
                        fno_fut_lots[underlying] = lot_val
                    if fno_candidate_lots[underlying] <= 0:
                        fno_candidate_lots[underlying] = lot_val

            fno_symbols = {
                sym
                for sym in fno_candidate_lots
                if _is_clean_equity_ticker(sym, index_names)
            }

            if next_fo_key_map:
                FO_SYMBOL_KEY_MAP = next_fo_key_map

            if not fno_symbols:
                print(
                    f"FNO_SYNC_WARN: 0 clean F&O equity symbols parsed; keeping current {len(FNO_STOCKS)} stocks."
                )
                return

            existing_by_sym = {x["symbol"]: dict(x) for x in FNO_STOCKS}
            synced_list: List[Dict[str, Any]] = []

            for sym in sorted(fno_symbols):
                prev = existing_by_sym.get(sym)
                resolved_key = eq_key_map.get(sym) or (
                    prev["instrument_key"]
                    if prev and prev.get("instrument_key")
                    else f"NSE_EQ|{sym}"
                )
                resolved_lot = (
                    fno_fut_lots.get(sym)
                    or fno_candidate_lots.get(sym)
                    or (prev.get("lot_size") if prev else None)
                    or 1
                )
                resolved_name = eq_name_map.get(sym) or (
                    prev.get("name") if prev and prev.get("name") else sym
                )
                resolved_step = prev.get("strike_step", 10) if prev else 10

                synced_list.append(
                    {
                        "symbol": sym,
                        "name": resolved_name,
                        "segment": "STOCK",
                        "instrument_key": resolved_key,
                        "lot_size": resolved_lot,
                        "strike_step": resolved_step,
                    }
                )

            FNO_STOCKS = synced_list
            _rebuild_symbol_map()
            _FNO_LAST_SYNC_TS = time.monotonic()
            _FNO_SYNC_SUCCESS = True
            print(f"FNO_UNIVERSE_SYNCED: {len(FNO_STOCKS)} clean F&O stocks loaded.")
        except Exception as exc:
            print("FNO_SYNC_ERR:", repr(exc), f"| Active list size: {len(FNO_STOCKS)}")


def is_market_open(now_ist: Optional[datetime] = None) -> bool:
    current = now_ist or datetime.now(IST)
    if current.weekday() >= 5:
        return False
    curr_t = current.time()
    return MARKET_OPEN_TIME <= curr_t <= MARKET_CLOSE_TIME


_SYMBOL_INPUT_RE = re.compile(r"^[A-Za-z0-9_.\-&|^ ]{1,64}$")
_EXPIRY_INPUT_RE = re.compile(r"^\d{4}-\d{2}-\d{2}$")
_STATE_INPUT_RE = re.compile(r"^[A-Za-z0-9._:/-]{1,256}$")
_INSTRUMENT_KEY_INPUT_RE = re.compile(r"^[A-Za-z0-9_ |:-]{3,80}$")
_VALID_NORMALIZED_INTERVALS: Set[str] = {
    "1m", "3m", "5m", "15m", "30m", "1H", "2H", "4H", "1D", "1W", "1M"
}
_VALID_INSTRUMENTS: Set[str] = {"SPOT", "FUT", "CE", "PE", "OPT", "OPTION"}


def _validate_symbol_input(symbol: str) -> str:
    clean = str(symbol or "").strip()
    if not clean or len(clean) > 64 or not _SYMBOL_INPUT_RE.match(clean):
        raise HTTPException(status_code=400, detail="Invalid symbol format")
    return clean.upper()


def _validate_expiry_input(expiry: Optional[str]) -> Optional[str]:
    if expiry is None:
        return None
    clean = str(expiry).strip()
    if not clean:
        return None
    if len(clean) > 20 or not _EXPIRY_INPUT_RE.match(clean):
        raise HTTPException(status_code=400, detail="Invalid expiry format; expected YYYY-MM-DD")
    try:
        datetime.strptime(clean, "%Y-%m-%d")
    except ValueError:
        raise HTTPException(status_code=400, detail="Invalid expiry date")
    return clean


def _validate_interval_input(interval: str) -> str:
    clean = str(interval or "").strip()
    if not clean or len(clean) > 16:
        raise HTTPException(status_code=400, detail="Invalid candle interval")
    norm = _normalize_candle_interval(clean)
    if norm not in _VALID_NORMALIZED_INTERVALS:
        raise HTTPException(status_code=400, detail="Unsupported candle interval")
    return clean


def _validate_instrument_input(instrument: str) -> str:
    clean = str(instrument or "SPOT").strip().upper()
    if not clean or len(clean) > 16 or clean not in _VALID_INSTRUMENTS:
        raise HTTPException(status_code=400, detail="Invalid instrument parameter")
    return clean


def _validate_strike_input(strike: Optional[float]) -> Optional[float]:
    if strike is None:
        return None
    try:
        val = float(strike)
    except Exception:
        raise HTTPException(status_code=400, detail="Invalid strike value")
    if math.isnan(val) or math.isinf(val) or val <= 0 or val > 1_000_000:
        raise HTTPException(status_code=400, detail="Strike value out of range")
    return val


def _validate_state_input(state: Optional[str]) -> Optional[str]:
    if state is None:
        return None
    clean = str(state).strip()
    if not clean:
        return None
    if len(clean) > 256 or not _STATE_INPUT_RE.match(clean):
        raise HTTPException(status_code=400, detail="Invalid OAuth state parameter")
    return clean


def _validate_instrument_key_input(instrument_key: Optional[str]) -> str:
    if instrument_key is None:
        return ""
    clean = str(instrument_key).strip()
    if not clean:
        return ""
    if len(clean) > 80 or "|" not in clean or not _INSTRUMENT_KEY_INPUT_RE.match(clean):
        raise HTTPException(status_code=400, detail="Invalid instrument_key format")
    return clean


def _validate_optional_iso_date(value: Optional[str], field_name: str) -> Optional[str]:
    if value is None:
        return None
    clean = str(value).strip()
    if not clean:
        return None
    if not re.match(r"^\d{4}-\d{2}-\d{2}$", clean):
        raise HTTPException(status_code=400, detail=f"Invalid {field_name} format (expected YYYY-MM-DD)")
    try:
        datetime.strptime(clean, "%Y-%m-%d")
    except ValueError:
        raise HTTPException(status_code=400, detail=f"Invalid {field_name} date")
    return clean


def _validate_before_input(before: Optional[str]) -> Tuple[Optional[str], Optional[int]]:
    if before is None:
        return None, None
    clean = str(before).strip()
    if not clean:
        return None, None
    if len(clean) > 32:
        raise HTTPException(status_code=400, detail="Invalid before cursor")
    if re.match(r"^\d{4}-\d{2}-\d{2}$", clean):
        try:
            dt = datetime.strptime(clean, "%Y-%m-%d").replace(tzinfo=IST)
            return clean, int(dt.timestamp())
        except ValueError:
            raise HTTPException(status_code=400, detail="Invalid before date")
    try:
        num = int(float(clean))
    except Exception:
        raise HTTPException(status_code=400, detail="Invalid before cursor")
    if num <= 0 or num > 4_102_444_800:  # 2100-01-01
        raise HTTPException(status_code=400, detail="before cursor out of range")
    return str(num), num


def _apply_candle_pagination(
    candles: List[Dict[str, Any]],
    before_ts: Optional[int],
    from_date: Optional[str],
    to_date: Optional[str],
    limit: Optional[int],
    is_daily: bool,
    history_capped_by_source: bool,
    target_lookback_days: int,
) -> Tuple[List[Dict[str, Any]], Dict[str, Any]]:
    filtered = list(candles or [])
    if from_date:
        from_ts = int(datetime.strptime(from_date, "%Y-%m-%d").replace(tzinfo=IST).timestamp())
        filtered = [b for b in filtered if _candle_time_to_sort_ts(b.get("time")) >= from_ts]
    if to_date:
        to_end_ts = int(
            datetime.strptime(to_date, "%Y-%m-%d")
            .replace(hour=23, minute=59, second=59, tzinfo=IST)
            .timestamp()
        )
        filtered = [b for b in filtered if _candle_time_to_sort_ts(b.get("time")) <= to_end_ts]
    if before_ts is not None:
        filtered = [b for b in filtered if _candle_time_to_sort_ts(b.get("time")) < before_ts]

    total_matching = len(filtered)
    has_more = False
    if limit is not None and limit > 0 and total_matching > limit:
        page = filtered[-limit:]
        has_more = True
    else:
        page = filtered

    oldest_time: Any = page[0]["time"] if page else None
    newest_time: Any = page[-1]["time"] if page else None

    if not has_more and page and not history_capped_by_source:
        oldest_ts = _candle_time_to_sort_ts(oldest_time)
        target_start_ts = int(
            (datetime.now(IST) - timedelta(days=target_lookback_days)).timestamp()
        )
        # More history may be fetchable if our oldest bar is still newer than target window
        buffer_sec = 7 * 86400 if is_daily else 3 * 86400
        if oldest_ts > target_start_ts + buffer_sec:
            has_more = True

    return page, {
        "has_more": bool(has_more),
        "oldest_time": oldest_time,
        "newest_time": newest_time,
        "history_capped_by_source": bool(history_capped_by_source),
        "target_lookback_days": int(target_lookback_days),
        "total_cached_bars": len(candles or []),
    }


def _sanitize_bearer_token(raw: str) -> str:
    tok = str(raw or "").strip()
    if not tok or len(tok) > 4096:
        return ""
    if re.search(r"[\s\x00-\x1f\x7f]", tok):
        return ""
    return tok


def resolve_effective_upstox_token(header_token: Optional[str] = None) -> str:
    if header_token and str(header_token).strip():
        tok = str(header_token).strip()
        if tok.lower().startswith("bearer "):
            tok = tok[7:].strip()
        tok = _sanitize_bearer_token(tok)
        if not tok:
            return ""
        if tok.startswith("oc_sess_"):
            return _resolve_session_token(tok)
        return tok
    ctx_tok = _UPSTOX_TOKEN_CTX.get()
    if ctx_tok and str(ctx_tok).strip():
        tok = str(ctx_tok).strip()
        if tok.lower().startswith("bearer "):
            tok = tok[7:].strip()
        tok = _sanitize_bearer_token(tok)
        if not tok:
            return ""
        if tok.startswith("oc_sess_"):
            return _resolve_session_token(tok)
        return tok
    if _UPSTOX_SESSION_INVALID_CTX.get():
        return ""
    return os.getenv("UPSTOX_ACCESS_TOKEN", "").strip() or UPSTOX_ACCESS_TOKEN


def _token_fingerprint(token: Optional[str]) -> str:
    tok = str(token or "").strip()
    if not tok:
        return "ANON"
    return hashlib.sha256(tok.encode("utf-8")).hexdigest()[:16]


def get_auth_headers(explicit_token: Optional[str] = None) -> Dict[str, str]:
    token = resolve_effective_upstox_token(explicit_token)
    if not token:
        print("[UPSTOX_AUTH_ERROR] Upstox access token is missing or empty")
        raise HTTPException(
            status_code=401,
            detail="Authentication required",
        )
    return {
        "Accept": "application/json",
        "Authorization": f"Bearer {token}",
    }


def resolve_symbol(symbol: str) -> Dict[str, Any]:
    sym = symbol.upper().strip()
    if sym in SYMBOL_MAP:
        return SYMBOL_MAP[sym]
    if sym in SPECIAL_INDEX_MAP:
        return dict(SPECIAL_INDEX_MAP[sym])
    return {
        "symbol": sym,
        "name": sym,
        "segment": "STOCK",
        "instrument_key": f"NSE_EQ|{sym}",
        "lot_size": 1,
        "strike_step": 10,
    }


async def fetch_upstox_get(
    client: httpx.AsyncClient, path: str, params: Optional[Dict[str, Any]] = None
) -> Dict[str, Any]:
    global _UPSTOX_LAST_REQ_TS, _UPSTOX_COOLDOWN_UNTIL
    if path.startswith("http://") or path.startswith("https://"):
        url = path
    elif path.startswith("/v3/"):
        url = f"{UPSTOX_V3_BASE_URL}{path[3:]}"
    elif path.startswith("/v2/"):
        url = f"{UPSTOX_BASE_URL}{path[3:]}"
    else:
        url = f"{UPSTOX_BASE_URL}{path}"
    last_err: Optional[Exception] = None
    upstox_sem, pacing_lock = _get_upstox_rate_guards()

    for attempt in range(4):
        try:
            async with upstox_sem:
                async with pacing_lock:
                    now_ts = time.monotonic()
                    if now_ts < _UPSTOX_COOLDOWN_UNTIL:
                        await asyncio.sleep(_UPSTOX_COOLDOWN_UNTIL - now_ts)
                        now_ts = time.monotonic()
                    elapsed = now_ts - _UPSTOX_LAST_REQ_TS
                    if elapsed < _UPSTOX_MIN_GAP_SEC:
                        await asyncio.sleep(_UPSTOX_MIN_GAP_SEC - elapsed)
                    _UPSTOX_LAST_REQ_TS = time.monotonic()

                resp = await client.get(
                    url, headers=get_auth_headers(), params=params, timeout=22.0
                )

            if resp.status_code == 200:
                payload = resp.json()
                if "/historical-candle" in url:
                    candles_data = (
                        payload.get("data", {}).get("candles")
                        if isinstance(payload, dict)
                        else None
                    )
                    if not candles_data:
                        short_body = _redact_sensitive_text((resp.text or "").strip().replace("\n", " ")[:240])
                        print(
                            f"[UPSTOX_EMPTY_CANDLES] path={path.split('?')[0]} status={resp.status_code} body={short_body}"
                        )
                return payload

            short_body = _redact_sensitive_text((resp.text or "").strip().replace("\n", " ")[:300])
            body_lower = short_body.lower()
            is_rate_limited = resp.status_code == 429 or (
                resp.status_code in (403, 503)
                and (
                    "error 1015" in body_lower
                    or "1015" in body_lower
                    or "rate limit" in body_lower
                )
            )
            print(
                f"[UPSTOX_NON_200] path={path.split('?')[0]} status={resp.status_code} attempt={attempt + 1}"
            )
            if is_rate_limited and attempt < len(_UPSTOX_RATE_LIMIT_BACKOFFS):
                delay = _UPSTOX_RATE_LIMIT_BACKOFFS[attempt]
                _UPSTOX_COOLDOWN_UNTIL = max(
                    _UPSTOX_COOLDOWN_UNTIL, time.monotonic() + delay
                )
                print(
                    f"[UPSTOX_RATE_LIMIT_BACKOFF] path={path.split('?')[0]} status={resp.status_code} retry_in={delay:.1f}s attempt={attempt + 1}"
                )
                await asyncio.sleep(delay)
                continue

            if resp.status_code in (502, 503, 504) and attempt < 3:
                delay = 1.0 * (attempt + 1)
                await asyncio.sleep(delay)
                continue

            safe_detail_map = {
                400: "Invalid market data request",
                401: "Authentication failed",
                403: "Upstream rate limit or access denied" if is_rate_limited else "Access forbidden",
                404: "Market data or contract not found",
                429: "Upstream market data rate limit exceeded",
                502: "Upstream market data error",
                503: "Upstream market data service unavailable",
                504: "Upstream request timed out",
            }
            raise _UpstreamHTTPException(
                status_code=resp.status_code,
                detail=safe_detail_map.get(resp.status_code, "Upstream market data request failed"),
                raw_hint=short_body,
            )
        except httpx.TimeoutException as exc:
            last_err = exc
            print(f"[UPSTOX_TIMEOUT] path={path.split('?')[0]} attempt={attempt + 1}")
            if attempt < 3:
                await asyncio.sleep(0.5 * (attempt + 1))
                continue
            raise HTTPException(status_code=504, detail="Upstream request timed out")
        except HTTPException:
            raise
        except Exception as exc:
            last_err = exc
            print(f"[UPSTOX_REQUEST_ERR] path={path.split('?')[0]} attempt={attempt + 1} type={type(exc).__name__}")
            raise

    if last_err:
        raise HTTPException(status_code=502, detail="Upstream market data request failed")
    raise HTTPException(status_code=504, detail="Upstream request timed out")


async def resolve_symbol_expiries(
    client: httpx.AsyncClient, instrument_key: str, requested_expiry: Optional[str]
) -> Tuple[str, List[str], List[Dict[str, Any]]]:
    payload = await fetch_upstox_get(
        client, "/option/contract", params={"instrument_key": instrument_key}
    )
    contracts = payload.get("data", [])
    expiries = sorted({c.get("expiry") for c in contracts if c.get("expiry")})
    if not expiries:
        raise HTTPException(
            status_code=404,
            detail="No active option expiries found for requested symbol",
        )

    if requested_expiry and requested_expiry in expiries:
        chosen = requested_expiry
    else:
        today_str = datetime.now(IST).strftime("%Y-%m-%d")
        upcoming = [e for e in expiries if e >= today_str]
        chosen = upcoming[0] if upcoming else expiries[-1]

    expiry_contracts = [c for c in contracts if c.get("expiry") == chosen]
    return chosen, expiries, expiry_contracts


async def fetch_live_spot_and_fut(
    client: httpx.AsyncClient,
    meta: Dict[str, Any],
    contracts: List[Dict[str, Any]],
    chain_spot: float,
) -> Tuple[float, Optional[float], Optional[str]]:
    spot_price = chain_spot
    fut_price: Optional[float] = None
    fut_instrument_key: Optional[str] = None

    fut_contracts = [
        c
        for c in contracts
        if str(c.get("instrument_type", "")).upper() in ("FUT", "FUTIDX", "FUTSTK")
    ]
    fut_contracts.sort(key=lambda c: str(c.get("expiry", "")))
    if fut_contracts:
        fut_instrument_key = fut_contracts[0].get("instrument_key")

    keys_to_fetch: List[str] = []
    if meta["instrument_key"]:
        keys_to_fetch.append(meta["instrument_key"])
    if fut_instrument_key and fut_instrument_key not in keys_to_fetch:
        keys_to_fetch.append(fut_instrument_key)

    if keys_to_fetch:
        try:
            ltp_resp = await fetch_upstox_get(
                client,
                "/market-quote/ltp",
                params={"instrument_key": ",".join(keys_to_fetch)},
            )
            ltp_data = ltp_resp.get("data") or {}
            for _, info in ltp_data.items():
                ikey = info.get("instrument_token") or info.get("instrument_key")
                last_p = info.get("last_price")
                if last_p is None:
                    continue
                if ikey == meta["instrument_key"]:
                    spot_price = float(last_p)
                elif fut_instrument_key and ikey == fut_instrument_key:
                    fut_price = float(last_p)
        except Exception:
            pass

    return spot_price, fut_price, fut_instrument_key


async def fetch_live_india_vix(client: Optional[httpx.AsyncClient]) -> Dict[str, Optional[float]]:
    """Fetch live India VIX quote using the active user/context Upstox token."""
    vix_ltp: Optional[float] = None
    vix_prev_close: Optional[float] = None
    vix_change_pct: Optional[float] = None

    def _extract_vix_fields(
        payload: Any,
    ) -> Tuple[Optional[float], Optional[float], Optional[float]]:
        data = payload.get("data") if isinstance(payload, dict) else None
        if not isinstance(data, dict):
            return None, None, None
        for k, info in data.items():
            if not isinstance(info, dict):
                continue
            ikey = (
                str(
                    info.get("instrument_token")
                    or info.get("instrument_key")
                    or k
                    or ""
                )
                .strip()
                .lower()
            )
            k_str = str(k or "").strip()
            k_norm = k_str.lower()
            if (
                "india vix" not in ikey
                and "india vix" not in k_norm
                and "india vix" not in k_str.lower()
            ):
                continue
            raw_ltp = info.get("last_price")
            if raw_ltp is None:
                continue
            try:
                ltp_val = float(raw_ltp)
            except Exception:
                continue
            if ltp_val <= 0 or math.isnan(ltp_val) or math.isinf(ltp_val):
                continue

            ltp_clean = round(ltp_val, 2)
            prev_clean: Optional[float] = None
            net_chg = info.get("net_change")
            ohlc = info.get("ohlc") if isinstance(info.get("ohlc"), dict) else {}

            if net_chg is not None:
                try:
                    calc_prev = ltp_val - float(net_chg)
                    if (
                        calc_prev > 0
                        and not math.isnan(calc_prev)
                        and not math.isinf(calc_prev)
                    ):
                        prev_clean = round(calc_prev, 2)
                except Exception:
                    pass

            if prev_clean is None and ohlc.get("close") is not None:
                try:
                    c_val = float(ohlc["close"])
                    if c_val > 0 and not math.isnan(c_val) and not math.isinf(c_val):
                        prev_clean = round(c_val, 2)
                except Exception:
                    pass

            chg_pct: Optional[float] = None
            if prev_clean is not None and prev_clean > 0:
                chg_pct = round(((ltp_clean - prev_clean) / prev_clean) * 100.0, 2)

            return ltp_clean, prev_clean, chg_pct
        return None, None, None

    if client is None:
        client = await get_http_client()

    upstox_sem, pacing_lock = _get_upstox_rate_guards()

    async def _fetch_vix_endpoint(path: str) -> Optional[Any]:
        global _UPSTOX_LAST_REQ_TS, _UPSTOX_COOLDOWN_UNTIL
        url = f"{UPSTOX_BASE_URL}{path}"
        req_headers = get_auth_headers()
        for attempt in range(4):
            async with upstox_sem:
                async with pacing_lock:
                    now_ts = time.monotonic()
                    if now_ts < _UPSTOX_COOLDOWN_UNTIL:
                        await asyncio.sleep(_UPSTOX_COOLDOWN_UNTIL - now_ts)
                        now_ts = time.monotonic()
                    elapsed = now_ts - _UPSTOX_LAST_REQ_TS
                    if elapsed < _UPSTOX_MIN_GAP_SEC:
                        await asyncio.sleep(_UPSTOX_MIN_GAP_SEC - elapsed)
                    _UPSTOX_LAST_REQ_TS = time.monotonic()
                resp = await client.get(
                    url,
                    headers=req_headers,
                    params={"instrument_key": _INDIA_VIX_KEY},
                    timeout=10.0,
                )
            if resp.status_code == 200:
                return resp.json()
            short_body = _redact_sensitive_text((resp.text or "").strip().replace("\n", " ")[:300])
            body_lower = short_body.lower()
            is_rate_limited = resp.status_code == 429 or (
                resp.status_code in (403, 503)
                and (
                    "error 1015" in body_lower
                    or "1015" in body_lower
                    or "rate limit" in body_lower
                )
            )
            print(
                f"[INDIA_VIX_NON_200] path={path} status={resp.status_code} attempt={attempt + 1}"
            )
            if is_rate_limited and attempt < len(_UPSTOX_RATE_LIMIT_BACKOFFS):
                delay = _UPSTOX_RATE_LIMIT_BACKOFFS[attempt]
                _UPSTOX_COOLDOWN_UNTIL = max(
                    _UPSTOX_COOLDOWN_UNTIL, time.monotonic() + delay
                )
                print(
                    f"[INDIA_VIX_RATE_LIMIT_BACKOFF] path={path} status={resp.status_code} retry_in={delay:.1f}s attempt={attempt + 1}"
                )
                await asyncio.sleep(delay)
                continue
            if resp.status_code in (502, 503, 504) and attempt < 3:
                await asyncio.sleep(1.0 * (attempt + 1))
                continue
            return None
        return None

    try:
        quotes_resp = await _fetch_vix_endpoint("/market-quote/quotes")
        vix_ltp, vix_prev_close, vix_change_pct = _extract_vix_fields(quotes_resp)
    except Exception as exc:
        print(f"[INDIA_VIX_QUOTES_ERR] err={repr(exc)}")

    if vix_ltp is None:
        try:
            ltp_resp = await _fetch_vix_endpoint("/market-quote/ltp")
            vix_ltp, vix_prev_close, vix_change_pct = _extract_vix_fields(ltp_resp)
        except Exception as exc:
            print(f"[INDIA_VIX_LTP_ERR] err={repr(exc)}")

    return {
        "vix_ltp": vix_ltp,
        "vix_prev_close": vix_prev_close,
        "vix_change_pct": vix_change_pct,
    }


def _load_iv_history_unlocked(force_reload: bool = False) -> None:
    global _IV_HISTORY_LOADED, _IV_HISTORY_CACHE, _IV_HISTORY_FILE
    if _IV_HISTORY_LOADED and not force_reload:
        return
    loaded: Dict[str, Dict[str, float]] = {}
    candidate_paths = [_IV_HISTORY_FILE]
    if _IV_HISTORY_FALLBACK_FILE not in candidate_paths:
        candidate_paths.append(_IV_HISTORY_FALLBACK_FILE)

    for path in candidate_paths:
        if not path or not os.path.exists(path):
            continue
        try:
            with open(path, "r", encoding="utf-8") as fh:
                raw = json.load(fh)
            if isinstance(raw, dict):
                for sym, entries in raw.items():
                    if not isinstance(entries, dict):
                        continue
                    sym_key = str(sym).strip().upper()
                    clean_entries: Dict[str, float] = {}
                    for dt_str, iv_val in entries.items():
                        try:
                            v = float(iv_val)
                        except Exception:
                            continue
                        if v > 0 and not math.isnan(v) and not math.isinf(v):
                            clean_entries[str(dt_str).strip()[:10]] = round(v, 2)
                    if clean_entries:
                        sorted_dates = sorted(clean_entries.keys())[-_IV_HISTORY_MAX_DAYS:]
                        loaded[sym_key] = {d: clean_entries[d] for d in sorted_dates}
            _IV_HISTORY_FILE = os.path.abspath(path)
            break
        except Exception as exc:
            print(f"[IV_HISTORY_LOAD_ERR] path={path} err={repr(exc)}")
    _IV_HISTORY_CACHE = loaded
    _IV_HISTORY_LOADED = True


def _save_iv_history_unlocked() -> None:
    global _IV_HISTORY_FILE
    targets = [os.path.abspath(_IV_HISTORY_FILE)]
    fallback_abs = os.path.abspath(_IV_HISTORY_FALLBACK_FILE)
    if fallback_abs not in targets:
        targets.append(fallback_abs)

    for target_path in targets:
        try:
            parent_dir = os.path.dirname(target_path)
            if parent_dir:
                os.makedirs(parent_dir, exist_ok=True)
            tmp_path = f"{target_path}.tmp.{os.getpid()}.{threading.get_ident()}"
            with open(tmp_path, "w", encoding="utf-8") as fh:
                json.dump(_IV_HISTORY_CACHE, fh, indent=2, sort_keys=True)
            os.replace(tmp_path, target_path)
            _IV_HISTORY_FILE = target_path
            return
        except Exception as exc:
            print(f"[IV_HISTORY_SAVE_ERR] path={target_path} err={repr(exc)}")


def _compute_atm_iv(
    strikes_out: List[Dict[str, Any]], spot_price: float
) -> Optional[float]:
    if not strikes_out:
        return None
    if spot_price and spot_price > 0:
        ordered = sorted(
            strikes_out,
            key=lambda r: abs(float(r.get("strike") or 0.0) - float(spot_price)),
        )
        atm_ivs: List[float] = []
        for row in ordered[:1]:
            for side in ("call", "put"):
                iv_val = float((row.get(side) or {}).get("iv") or 0.0)
                if iv_val > 0 and not math.isnan(iv_val) and not math.isinf(iv_val):
                    atm_ivs.append(iv_val)
        if atm_ivs:
            return round(sum(atm_ivs) / len(atm_ivs), 2)

        near_ivs: List[float] = []
        for row in ordered[:2]:
            for side in ("call", "put"):
                iv_val = float((row.get(side) or {}).get("iv") or 0.0)
                if iv_val > 0 and not math.isnan(iv_val) and not math.isinf(iv_val):
                    near_ivs.append(iv_val)
        if near_ivs:
            return round(sum(near_ivs) / len(near_ivs), 2)

    all_ivs: List[float] = []
    for row in strikes_out:
        for side in ("call", "put"):
            iv_val = float((row.get(side) or {}).get("iv") or 0.0)
            if iv_val > 0 and not math.isnan(iv_val) and not math.isinf(iv_val):
                all_ivs.append(iv_val)
    if all_ivs:
        return round(sum(all_ivs) / len(all_ivs), 2)
    return None


def _record_and_compute_ivp(
    symbol: str, atm_iv: Optional[float], now_ist: Optional[datetime] = None
) -> Optional[float]:
    if atm_iv is None or atm_iv <= 0 or math.isnan(atm_iv) or math.isinf(atm_iv):
        return None

    sym_key = str(symbol or "").strip().upper()
    if not sym_key:
        return None
    today_str = (now_ist or datetime.now(IST)).strftime("%Y-%m-%d")
    current_atm_iv = round(float(atm_iv), 2)

    with _IV_HISTORY_LOCK:
        _load_iv_history_unlocked()
        sym_hist = dict(_IV_HISTORY_CACHE.get(sym_key) or {})
        hist_ivs = [
            float(val)
            for dt_k, val in sym_hist.items()
            if dt_k != today_str and float(val) > 0
        ]
        sym_hist[today_str] = current_atm_iv
        trimmed_dates = sorted(sym_hist.keys())[-_IV_HISTORY_MAX_DAYS:]
        updated_hist = {d: sym_hist[d] for d in trimmed_dates}
        _IV_HISTORY_CACHE[sym_key] = updated_hist
        _save_iv_history_unlocked()
        total_days = len(updated_hist)

        if not hist_ivs or total_days < 2:
            if sym_key not in _IVP_INSUFFICIENT_NOTICE_LOGGED:
                _IVP_INSUFFICIENT_NOTICE_LOGGED.add(sym_key)
                print(
                    f"[IVP_NOTICE] symbol={sym_key} ivp=None "
                    f"(fewer than 2 distinct trading days in {_IV_HISTORY_FILE}; "
                    f"recorded_days={total_days})"
                )
            return None

    return round(
        (sum(1 for h in hist_ivs if h < current_atm_iv) / len(hist_ivs)) * 100.0,
        1,
    )


def format_lakhs(val: float) -> str:
    abs_val = abs(val)
    if abs_val >= 10_000_000:
        return f"{abs_val / 10_000_000:.2f} Cr"
    return f"{abs_val / 100_000:.2f} L"


async def broadcast_oi_alert(alert: Dict[str, Any]) -> None:
    OI_HISTORY.appendleft(alert)
    dead_clients: List[WebSocket] = []
    for ws in list(ALERT_CLIENTS):
        try:
            await ws.send_json({"type": "OI_DROP_ALERT", "alert": alert})
        except Exception:
            dead_clients.append(ws)
    for dc in dead_clients:
        ALERT_CLIENTS.discard(dc)


async def evaluate_oi_drops(chain_data: Dict[str, Any]) -> List[Dict[str, Any]]:
    now_ist = datetime.now(IST)
    if not is_market_open(now_ist):
        return []

    symbol = chain_data["symbol"]
    expiry = chain_data["expiry"]
    spot = chain_data["spot_price"]
    triggered: List[Dict[str, Any]] = []

    for row in chain_data.get("rows", []):
        strike = row["strike"]
        for side_label, side_key in (("CE", "call"), ("PE", "put")):
            leg = row.get(side_key) or {}
            curr_oi = float(leg.get("oi") or 0)
            ltp = float(leg.get("ltp") or 0)
            cache_key = f"{symbol}:{expiry}:{strike}:{side_label}"

            prev_tick_oi = LAST_TICK_OI.get(cache_key)
            LAST_TICK_OI[cache_key] = curr_oi

            tick_drop = (
                (prev_tick_oi - curr_oi)
                if (prev_tick_oi is not None and prev_tick_oi > curr_oi)
                else 0.0
            )
            if tick_drop < MIN_OI_DROP_DEFAULT:
                continue

            step_bucket = int(tick_drop // 500_000)
            cool_key = f"{cache_key}:LIVE_SPIKE:{step_bucket}"
            last_sent = ALERT_COOLDOWN.get(cool_key)
            if last_sent and (now_ist - last_sent).total_seconds() < 180:
                continue

            ALERT_COOLDOWN[cool_key] = now_ist
            alert_obj = {
                "id": f"{cool_key}:{int(now_ist.timestamp())}",
                "symbol": symbol,
                "expiry": expiry,
                "strike": strike,
                "option_type": side_label,
                "ltp": ltp,
                "spot_price": spot,
                "current_oi": curr_oi,
                "oi_drop": tick_drop,
                "oi_drop_lakhs": round(tick_drop / 100_000.0, 2),
                "oi_drop_label": format_lakhs(tick_drop),
                "oi_change_pct": float(leg.get("oi_change_pct") or 0),
                "mode": "LIVE_SPIKE",
                "is_over_1cr": tick_drop >= MAX_OI_DROP_DEFAULT,
                "timestamp": now_ist.strftime("%H:%M:%S"),
                "iso_time": now_ist.isoformat(),
                "message": f"{symbol} {int(strike) if float(strike).is_integer() else strike} {side_label}: -{format_lakhs(tick_drop)} live OI unwound (LTP ₹{ltp})",
            }
            triggered.append(alert_obj)
            await broadcast_oi_alert(alert_obj)

    return triggered


def _get_default_expiries(
    now_ist: Optional[datetime] = None,
    symbol: Optional[str] = None,
    meta: Optional[Dict[str, Any]] = None,
) -> List[str]:
    curr = (now_ist or datetime.now(IST)).date()
    sym = str(symbol or (meta or {}).get("symbol") or "NIFTY").strip().upper()
    known_indices = {
        "NIFTY", "BANKNIFTY", "FINNIFTY", "MIDCPNIFTY",
        "SENSEX", "BANKEX", "^NSEI", "^NSEBANK", "^BSESN",
    }
    inst_type = str((meta or {}).get("instrument_type") or (meta or {}).get("type") or "").upper()
    is_index = (sym in known_indices) or ("INDEX" in inst_type)

    weekly_tuesday_indices = {"NIFTY", "^NSEI"}
    weekly_thursday_indices = {"SENSEX", "^BSESN"}

    if sym in weekly_tuesday_indices:
        days_ahead = (1 - curr.weekday()) % 7
        first_exp = curr + timedelta(days=days_ahead)
        second_exp = first_exp + timedelta(days=7)
        third_exp = second_exp + timedelta(days=14)
        return [
            first_exp.strftime("%Y-%m-%d"),
            second_exp.strftime("%Y-%m-%d"),
            third_exp.strftime("%Y-%m-%d"),
        ]

    if sym in weekly_thursday_indices:
        days_ahead = (3 - curr.weekday()) % 7
        first_exp = curr + timedelta(days=days_ahead)
        second_exp = first_exp + timedelta(days=7)
        third_exp = second_exp + timedelta(days=14)
        return [
            first_exp.strftime("%Y-%m-%d"),
            second_exp.strftime("%Y-%m-%d"),
            third_exp.strftime("%Y-%m-%d"),
        ]
    def _last_tuesday_of_month(year: int, month: int):
        if month == 12:
            next_month_first = curr.replace(year=year + 1, month=1, day=1)
        else:
            next_month_first = curr.replace(year=year, month=month + 1, day=1)
        last_day = next_month_first - timedelta(days=1)
        offset = (last_day.weekday() - 1) % 7
        return last_day - timedelta(days=offset)

    monthly_expiries: List[str] = []
    y, m = curr.year, curr.month
    for _ in range(6):
        exp_dt = _last_tuesday_of_month(y, m)
        if exp_dt >= curr:
            monthly_expiries.append(exp_dt.strftime("%Y-%m-%d"))
        if len(monthly_expiries) >= 3:
            break
        if m == 12:
            y += 1
            m = 1
        else:
            m += 1
    return monthly_expiries

async def _fetch_direct_yahoo_candles(
    yf_symbol: str, norm_iv: str
) -> List[Dict[str, Any]]:
    iv_lower = norm_iv.lower()
    spec_map: Dict[str, Tuple[str, Tuple[str, ...], bool]] = {
        "1m": ("1m", ("7d", "5d", "1d"), False),
        "3m": ("1m", ("7d", "5d", "1d"), False),
        "5m": ("5m", ("60d", "30d", "15d"), False),
        "15m": ("15m", ("60d", "30d", "15d"), False),
        "30m": ("30m", ("60d", "30d", "15d"), False),
        "1h": ("60m", ("730d", "365d", "180d", "60d"), False),
        "2h": ("60m", ("730d", "365d", "180d", "60d"), False),
        "4h": ("60m", ("730d", "365d", "180d", "60d"), False),
        "1d": ("1d", ("15y", "10y", "5y", "2y"), True),
        "1w": ("1wk", ("15y", "10y", "5y", "2y"), True),
    }
    if norm_iv == "1M":
        yf_interval, yf_ranges, is_daily = ("1mo", ("15y", "10y", "5y", "2y"), True)
    else:
        yf_interval, yf_ranges, is_daily = spec_map.get(
            iv_lower, ("1d", ("15y", "10y", "5y", "2y"), True)
        )

    client = await get_http_client()
    headers = {
        "User-Agent": (
            "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
            "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36"
        ),
        "Accept": "application/json,text/plain,*/*",
    }
    encoded_sym = quote(yf_symbol, safe="")

    # Attempt longest supported range first, gracefully falling back if Yahoo returns empty/4xx
    for yf_range in yf_ranges:
        urls = [
            f"https://query1.finance.yahoo.com/v8/finance/chart/{encoded_sym}?interval={yf_interval}&range={yf_range}",
            f"https://query2.finance.yahoo.com/v8/finance/chart/{encoded_sym}?interval={yf_interval}&range={yf_range}",
        ]
        for url in urls:
            try:
                resp = await client.get(url, headers=headers, timeout=14.0)
                if resp.status_code != 200:
                    continue
                data = resp.json()
                result_list = ((data.get("chart") or {}).get("result")) or []
                if not result_list:
                    continue
                res = result_list[0]
                timestamps = res.get("timestamp") or []
                quote_arr = ((res.get("indicators") or {}).get("quote")) or []
                if not timestamps or not quote_arr:
                    continue
                q0 = quote_arr[0]
                opens = q0.get("open") or []
                highs = q0.get("high") or []
                lows = q0.get("low") or []
                closes = q0.get("close") or []
                vols = q0.get("volume") or []

                candles: List[Dict[str, Any]] = []
                seen_times: Set[Any] = set()
                for idx_t, ts in enumerate(timestamps):
                    if idx_t >= len(closes) or closes[idx_t] is None:
                        continue
                    o_v = opens[idx_t] if idx_t < len(opens) and opens[idx_t] is not None else closes[idx_t]
                    h_v = highs[idx_t] if idx_t < len(highs) and highs[idx_t] is not None else closes[idx_t]
                    l_v = lows[idx_t] if idx_t < len(lows) and lows[idx_t] is not None else closes[idx_t]
                    c_v = float(closes[idx_t])
                    if any(math.isnan(float(x)) or math.isinf(float(x)) for x in (o_v, h_v, l_v, c_v)):
                        continue
                    v_raw = vols[idx_t] if idx_t < len(vols) and vols[idx_t] is not None else 0
                    v_int = int(float(v_raw))

                    dt = datetime.fromtimestamp(int(ts), tz=IST)
                    time_val: Any = dt.strftime("%Y-%m-%d") if is_daily else int(dt.timestamp())
                    if time_val in seen_times:
                        continue
                    seen_times.add(time_val)
                    candles.append(
                        {
                            "time": time_val,
                            "open": round(float(o_v), 2),
                            "high": round(float(h_v), 2),
                            "low": round(float(l_v), 2),
                            "close": round(c_v, 2),
                            "volume": v_int,
                            "oi": 0,
                        }
                    )
                if candles:
                    return candles
            except Exception as exc:
                print(f"[DIRECT_YAHOO_ERR] url={url} err={repr(exc)}")
                continue
    return []


async def _fetch_bse_sensex_spot() -> Optional[float]:
    client = await get_http_client()
    headers = {
        "User-Agent": (
            "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
            "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36"
        ),
        "Accept": "application/json, text/plain, */*",
        "Referer": "https://www.bseindia.com/",
        "Origin": "https://www.bseindia.com",
    }
    bse_urls = [
        "https://api.bseindia.com/BseIndiaAPI/api/GetSensexData/w",
        "https://api.bseindia.com/BseIndiaAPI/api/IndexHeader/w?Indx_code=16",
    ]
    for url in bse_urls:
        try:
            resp = await client.get(url, headers=headers, timeout=10.0)
            if resp.status_code != 200:
                continue
            payload = resp.json()
            if isinstance(payload, dict):
                for key in ("ltp", "LTP", "CurrValue", "currvalue", "LastTradedPrice"):
                    raw_v = payload.get(key)
                    if raw_v is not None:
                        cleaned = str(raw_v).replace(",", "").strip()
                        val = float(cleaned)
                        if val > 10000:
                            return val
                dr = payload.get("Data") or payload.get("data") or []
                if isinstance(dr, list) and dr:
                    for item in dr:
                        if isinstance(item, dict):
                            for k in ("ltp", "LTP", "CurrValue", "currvalue"):
                                if item.get(k) is not None:
                                    val = float(str(item[k]).replace(",", "").strip())
                                    if val > 10000:
                                        return val
        except Exception as exc:
            print(f"[BSE_SENSEX_ERR] url={url} err={repr(exc)}")
    return None


async def _fetch_nse_spot_price(symbol: str) -> Optional[float]:
    sym = str(symbol or "").strip().upper()
    if sym in ("SENSEX", "BSESN", "^BSESN"):
        bse_val = await _fetch_bse_sensex_spot()
        if bse_val is not None and bse_val > 0:
            return bse_val
        return None

    client = await get_http_client()
    headers = {
        "User-Agent": (
            "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
            "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36"
        ),
        "Accept": "application/json, text/plain, */*",
        "Referer": "https://www.nseindia.com/",
        "Accept-Language": "en-US,en;q=0.9",
    }
    try:
        await client.get("https://www.nseindia.com/", headers=headers, timeout=8.0)
        if sym in ("INDIAVIX", "INDIA VIX"):
            resp = await client.get(
                "https://www.nseindia.com/api/allIndices",
                headers=headers,
                timeout=10.0,
            )
            if resp.status_code == 200:
                payload = resp.json()
                for item in payload.get("data") or []:
                    idx_label = str(item.get("index") or item.get("indexSymbol") or "").strip().upper()
                    if idx_label == "INDIA VIX":
                        last_p = item.get("last")
                        if last_p is not None:
                            val = float(last_p)
                            if val > 0:
                                return val
        elif sym in ("NIFTY", "NIFTY50", "NIFTY 50", "BANKNIFTY", "FINNIFTY", "MIDCPNIFTY"):
            idx_name = "NIFTY 50" if sym in ("NIFTY", "NIFTY50", "NIFTY 50") else (
                "NIFTY BANK" if sym == "BANKNIFTY" else (
                    "NIFTY FIN SERVICE" if sym == "FINNIFTY" else "NIFTY MID SELECT"
                )
            )
            resp = await client.get(
                "https://www.nseindia.com/api/equity-stockIndices",
                params={"index": idx_name},
                headers=headers,
                timeout=10.0,
            )
            if resp.status_code == 200:
                payload = resp.json()
                for item in payload.get("data") or []:
                    if str(item.get("index") or "").upper() == idx_name or str(item.get("symbol") or "").upper() == idx_name:
                        last_p = item.get("last")
                        if last_p is not None:
                            val = float(last_p)
                            if val > 0:
                                return val
        else:
            resp = await client.get(
                "https://www.nseindia.com/api/quote-equity",
                params={"symbol": sym},
                headers=headers,
                timeout=10.0,
            )
            if resp.status_code == 200:
                payload = resp.json()
                last_p = ((payload.get("priceInfo") or {}).get("lastPrice"))
                if last_p is not None:
                    val = float(last_p)
                    if val > 0:
                        return val
    except Exception as exc:
        print(f"[NSE_SPOT_ERR] symbol={sym} err={repr(exc)}")
    return None


_BHAVCOPY_INDEX_ALIASES: Dict[str, str] = {
    "NIFTY 50": "NIFTY",
    "NIFTY50": "NIFTY",
    "NIFTY": "NIFTY",
    "NIFTY BANK": "BANKNIFTY",
    "NIFTYBANK": "BANKNIFTY",
    "BANKNIFTY": "BANKNIFTY",
    "NIFTY FIN SERVICE": "FINNIFTY",
    "NIFTY FINANCIAL SERVICES": "FINNIFTY",
    "FINNIFTY": "FINNIFTY",
    "NIFTY MID SELECT": "MIDCPNIFTY",
    "NIFTY MIDCAP SELECT": "MIDCPNIFTY",
    "MIDCPNIFTY": "MIDCPNIFTY",
    "NIFTY NEXT 50": "NIFTYNXT50",
    "NIFTYNXT50": "NIFTYNXT50",
    "BSE SENSEX": "SENSEX",
    "SENSEX": "SENSEX",
    "INDIA VIX": "INDIAVIX",
    "INDIAVIX": "INDIAVIX",
}


def is_bhavcopy_window(now_ist: Optional[datetime] = None) -> bool:
    current = now_ist or datetime.now(IST)
    curr_t = current.time()
    # 19:00 IST (7:00 PM) through 09:15 IST (9:15 AM) next morning
    return curr_t >= BHAVCOPY_WINDOW_START or curr_t <= BHAVCOPY_WINDOW_END


def _bhavcopy_candidate_dates(now_ist: datetime) -> List[datetime]:
    # After 15:45 IST, today's EOD data is usually available on Yahoo/BSE and after 19:00 on NSE Bhavcopy
    base = now_ist if now_ist.time() >= dt_time(15, 45) else (now_ist - timedelta(days=1))
    dates: List[datetime] = []
    for offset in range(0, 6):
        d = base - timedelta(days=offset)
        if d.weekday() < 5:
            dates.append(d)
    return dates


def _store_bhavcopy_bar(
    sym: str,
    date_str: str,
    o_val: float,
    h_val: float,
    l_val: float,
    c_val: float,
    vol_val: int = 0,
    source_tag: str = "BHAVCOPY_EOD",
) -> None:
    if c_val <= 0:
        return
    key = sym.upper().strip()
    now_mono = time.monotonic()
    prev_cached = _BHAVCOPY_OHLC_CACHE.get(key)
    prev_bar_obj = prev_cached[0] if prev_cached and isinstance(prev_cached[0], dict) else {}
    prev_close_val = float(prev_bar_obj.get("close") or 0.0)
    if str(prev_bar_obj.get("time") or "")[:10] == str(date_str)[:10]:
        prev_close_val = float(prev_bar_obj.get("prev_close") or 0.0)

    o_clean = round(o_val if o_val > 0 else c_val, 2)
    h_clean = round(max(h_val, o_clean, c_val) if h_val > 0 else max(o_clean, c_val), 2)
    l_clean = round(min(l_val, o_clean, c_val) if l_val > 0 else min(o_clean, c_val), 2)
    c_clean = round(c_val, 2)
    prev_clean = round(prev_close_val, 2) if prev_close_val > 0 and abs(prev_close_val - c_clean) > 1e-6 else None

    bar = {
        "time": date_str,
        "open": o_clean,
        "high": h_clean,
        "low": l_clean,
        "close": c_clean,
        "prev_close": prev_clean,
        "volume": max(0, int(vol_val)),
        "oi": 0,
        "source": source_tag,
    }
    _BHAVCOPY_SPOT_CACHE[key] = (c_clean, date_str, now_mono)
    _BHAVCOPY_OHLC_CACHE[key] = (bar, now_mono)


def _parse_float_safe(raw_val: Any) -> float:
    if raw_val is None:
        return 0.0
    s = str(raw_val).replace(",", "").strip()
    if not s or s in ("-", "NA", "N/A", "null", "None"):
        return 0.0
    try:
        v = float(s)
        return 0.0 if (math.isnan(v) or math.isinf(v)) else v
    except Exception:
        return 0.0


async def _bulk_load_nse_index_bhavcopy(
    client: httpx.AsyncClient, headers: Dict[str, str], candidate_dates: List[datetime]
) -> bool:
    loaded_any = False
    for d in candidate_dates:
        ddmmyyyy = d.strftime("%d%m%Y")
        date_iso = d.strftime("%Y-%m-%d")
        urls = [
            f"https://nsearchives.nseindia.com/content/indices/ind_close_all_{ddmmyyyy}.csv",
            f"https://archives.nseindia.com/content/indices/ind_close_all_{ddmmyyyy}.csv",
        ]
        for url in urls:
            try:
                resp = await client.get(url, headers=headers, timeout=10.0)
                if resp.status_code != 200 or not resp.text or "<html" in resp.text[:200].lower():
                    continue
                reader = csv.DictReader(io.StringIO(resp.text))
                for row in reader:
                    norm = {str(k).strip().upper(): str(v).strip() for k, v in row.items() if k}
                    idx_raw = (norm.get("INDEX NAME") or norm.get("INDEX") or "").upper()
                    mapped_sym = _BHAVCOPY_INDEX_ALIASES.get(idx_raw)
                    if not mapped_sym:
                        continue
                    c_v = _parse_float_safe(norm.get("CLOSING INDEX VALUE") or norm.get("CLOSE"))
                    if c_v <= 0:
                        continue
                    o_v = _parse_float_safe(norm.get("OPEN INDEX VALUE") or norm.get("OPEN"))
                    h_v = _parse_float_safe(norm.get("HIGH INDEX VALUE") or norm.get("HIGH"))
                    l_v = _parse_float_safe(norm.get("LOW INDEX VALUE") or norm.get("LOW"))
                    vol_v = int(_parse_float_safe(norm.get("VOLUME") or norm.get("TOTTRDQTY")))
                    _store_bhavcopy_bar(mapped_sym, date_iso, o_v, h_v, l_v, c_v, vol_v, "NSE_INDEX_BHAVCOPY")
                    loaded_any = True
                if loaded_any:
                    return True
            except Exception:
                continue
    return loaded_any


async def _bulk_load_nse_cm_bhavcopy(
    client: httpx.AsyncClient, headers: Dict[str, str], candidate_dates: List[datetime]
) -> bool:
    import zipfile

    loaded_any = False
    for d in candidate_dates:
        ymd = d.strftime("%Y%m%d")
        dmy_upper = d.strftime("%d%b%Y").upper()
        date_iso = d.strftime("%Y-%m-%d")
        nse_cm_urls = [
            f"https://nsearchives.nseindia.com/content/cm/BhavCopy_NSE_CM_0_0_0_{ymd}_F_0000.csv.zip",
            f"https://archives.nseindia.com/content/historical/EQUITIES/{d.strftime('%Y')}/{d.strftime('%b').upper()}/cm{dmy_upper}bhav.csv.zip",
        ]
        for url in nse_cm_urls:
            try:
                resp = await client.get(url, headers=headers, timeout=12.0)
                if resp.status_code != 200 or not resp.content or len(resp.content) < 200:
                    continue
                with zipfile.ZipFile(io.BytesIO(resp.content)) as zf:
                    csv_names = [n for n in zf.namelist() if n.lower().endswith(".csv")]
                    if not csv_names:
                        continue
                    raw_text = zf.read(csv_names[0]).decode("utf-8", errors="ignore")
                    reader = csv.DictReader(io.StringIO(raw_text))
                    for row in reader:
                        norm = {str(k).strip().upper(): str(v).strip() for k, v in row.items() if k}
                        tkr = (norm.get("TCKRSYMB") or norm.get("SYMBOL") or "").upper()
                        mkt_seg = (norm.get("SCTYSRS") or norm.get("SERIES") or "").upper()
                        if not tkr or mkt_seg not in ("EQ", "BE", "BZ", ""):
                            continue
                        c_v = _parse_float_safe(norm.get("CLSPRIC") or norm.get("CLOSE") or norm.get("PREVCLSG"))
                        if c_v <= 0:
                            continue
                        o_v = _parse_float_safe(norm.get("OPNPRIC") or norm.get("OPEN"))
                        h_v = _parse_float_safe(norm.get("HGHPRIC") or norm.get("HIGH"))
                        l_v = _parse_float_safe(norm.get("LWPRIC") or norm.get("LOW"))
                        vol_v = int(_parse_float_safe(norm.get("TTLTRADGVOL") or norm.get("TOTTRDQTY")))
                        _store_bhavcopy_bar(tkr, date_iso, o_v, h_v, l_v, c_v, vol_v, "NSE_CM_BHAVCOPY")
                        loaded_any = True
                if loaded_any:
                    return True
            except Exception:
                continue
    return loaded_any


async def _bulk_load_bse_bhavcopy(
    client: httpx.AsyncClient, candidate_dates: List[datetime]
) -> bool:
    import zipfile

    bse_headers = {
        "User-Agent": (
            "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
            "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36"
        ),
        "Accept": "*/*",
        "Referer": "https://www.bseindia.com/markets/MarketInfo/BhavCopy.aspx",
    }
    loaded_any = False
    for d in candidate_dates:
        ymd = d.strftime("%Y%m%d")
        ddmmyy = d.strftime("%d%m%y")
        date_iso = d.strftime("%Y-%m-%d")
        bse_urls = [
            f"https://www.bseindia.com/download/BhavCopy/Equity/BhavCopy_BSE_CM_0_0_0_{ymd}_F_0000.CSV",
            f"https://www.bseindia.com/download/BhavCopy/Equity/EQ_ISINCODE_{ddmmyy}.zip",
        ]
        for url in bse_urls:
            try:
                resp = await client.get(url, headers=bse_headers, timeout=12.0)
                if resp.status_code != 200 or not resp.content:
                    continue
                if url.lower().endswith(".zip"):
                    with zipfile.ZipFile(io.BytesIO(resp.content)) as zf:
                        csv_names = [n for n in zf.namelist() if n.lower().endswith(".csv")]
                        if not csv_names:
                            continue
                        raw_text = zf.read(csv_names[0]).decode("utf-8", errors="ignore")
                else:
                    raw_text = resp.text
                if "<html" in raw_text[:200].lower():
                    continue
                reader = csv.DictReader(io.StringIO(raw_text))
                for row in reader:
                    norm = {str(k).strip().upper(): str(v).strip() for k, v in row.items() if k}
                    tkr = (norm.get("TCKRSYMB") or norm.get("SC_NAME") or "").upper().rstrip(".")
                    if not tkr or tkr not in SYMBOL_MAP:
                        continue
                    c_v = _parse_float_safe(norm.get("CLSPRIC") or norm.get("CLOSE"))
                    if c_v <= 0:
                        continue
                    o_v = _parse_float_safe(norm.get("OPNPRIC") or norm.get("OPEN"))
                    h_v = _parse_float_safe(norm.get("HGHPRIC") or norm.get("HIGH"))
                    l_v = _parse_float_safe(norm.get("LWPRIC") or norm.get("LOW"))
                    vol_v = int(_parse_float_safe(norm.get("TTLTRADGVOL") or norm.get("NO_OF_SHRS")))
                    if tkr not in _BHAVCOPY_OHLC_CACHE:
                        _store_bhavcopy_bar(tkr, date_iso, o_v, h_v, l_v, c_v, vol_v, "BSE_BHAVCOPY")
                    loaded_any = True
                if loaded_any:
                    return True
            except Exception:
                continue
    return loaded_any


def _expected_latest_fo_bhavcopy_date(now_ist: Optional[datetime] = None) -> str:
    current = now_ist or datetime.now(IST)
    if current.weekday() < 5 and current.time() >= dt_time(18, 30):
        return current.date().strftime("%Y-%m-%d")
    d = current.date() - timedelta(days=1)
    while d.weekday() >= 5:
        d -= timedelta(days=1)
    return d.strftime("%Y-%m-%d")


def _is_fo_bhavcopy_stale(now_ist: Optional[datetime] = None) -> bool:
    if not _FO_BHAVCOPY_CACHE or not _FO_BHAVCOPY_ACTIVE_DATE:
        return True
    return _FO_BHAVCOPY_ACTIVE_DATE < _expected_latest_fo_bhavcopy_date(now_ist)


def _fo_bhavcopy_candidate_dates(now_ist: Optional[datetime] = None) -> List[Any]:
    current = now_ist or datetime.now(IST)
    today = current.date()
    return [today - timedelta(days=i) for i in range(10)]


async def _ensure_bhavcopy_loaded(now_ist: Optional[datetime] = None) -> None:
    current = now_ist or datetime.now(IST)
    day_bucket = current.strftime("%Y-%m-%d-%H")
    last_loaded = _BHAVCOPY_DOWNLOADED_DATES.get(day_bucket)
    bucket_fresh = bool(last_loaded and (time.monotonic() - last_loaded) < 1800)
    fo_stale = _is_fo_bhavcopy_stale(current)
    recheck_due = (
        not _FO_BHAVCOPY_CACHE
        or (
            fo_stale
            and (time.monotonic() - _FO_BHAVCOPY_LAST_CHECK_MONO)
            >= _FO_BHAVCOPY_RECHECK_INTERVAL_SEC
        )
    )
    if bucket_fresh and not recheck_due:
        return

    async with _BHAVCOPY_FETCH_LOCK:
        last_loaded = _BHAVCOPY_DOWNLOADED_DATES.get(day_bucket)
        bucket_fresh = bool(last_loaded and (time.monotonic() - last_loaded) < 1800)
        fo_stale = _is_fo_bhavcopy_stale(current)
        recheck_due = (
            not _FO_BHAVCOPY_CACHE
            or (
                fo_stale
                and (time.monotonic() - _FO_BHAVCOPY_LAST_CHECK_MONO)
                >= _FO_BHAVCOPY_RECHECK_INTERVAL_SEC
            )
        )
        if bucket_fresh and not recheck_due:
            return

        client = await get_http_client()
        nse_headers = {
            "User-Agent": (
                "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
                "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36"
            ),
            "Accept": "*/*",
            "Referer": "https://www.nseindia.com/",
        }
        fo_cand_dates = _fo_bhavcopy_candidate_dates(current)
        if not bucket_fresh:
            cand_dates = _bhavcopy_candidate_dates(current)
            await asyncio.gather(
                _bulk_load_nse_index_bhavcopy(client, nse_headers, cand_dates),
                _bulk_load_nse_cm_bhavcopy(client, nse_headers, cand_dates),
                _bulk_load_nse_fo_bhavcopy(client, nse_headers, fo_cand_dates),
                _bulk_load_bse_bhavcopy(client, cand_dates),
                return_exceptions=True,
            )
            _BHAVCOPY_DOWNLOADED_DATES[day_bucket] = time.monotonic()
        elif recheck_due:
            await _bulk_load_nse_fo_bhavcopy(client, nse_headers, fo_cand_dates)



def _normalize_fo_option_type(val: str) -> str:
    s = (val or "").strip().upper()
    if s in {"CE", "CALL", "C"}:
        return "CE"
    if s in {"PE", "PUT", "P"}:
        return "PE"
    return s


def _normalize_fo_expiry(raw_exp: str) -> str:
    s = (raw_exp or "").strip()
    if not s:
        return ""
    for fmt in ("%Y-%m-%d", "%d-%b-%Y", "%d-%B-%Y", "%d/%m/%Y", "%Y%m%d", "%d%b%Y"):
        try:
            return datetime.strptime(s, fmt).strftime("%Y-%m-%d")
        except ValueError:
            continue
    return s


async def _bulk_load_nse_fo_bhavcopy(
    client: httpx.AsyncClient,
    headers: Dict[str, str],
    candidate_dates: List[datetime],
) -> bool:
    import zipfile

    global _FO_BHAVCOPY_ACTIVE_DATE, _FO_BHAVCOPY_LAST_CHECK_MONO

    async with _FO_BHAVCOPY_LOCK:
        _FO_BHAVCOPY_LAST_CHECK_MONO = time.monotonic()
        loaded_any = bool(_FO_BHAVCOPY_CACHE)
        nse_headers = dict(headers or {})
        nse_headers.setdefault(
            "User-Agent",
            "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36",
        )
        nse_headers.setdefault("Accept", "*/*")
        nse_headers.setdefault("Accept-Language", "en-US,en;q=0.9")
        nse_headers["Referer"] = "https://www.nseindia.com/all-reports-derivatives"

        sortable_dates: List[Tuple[str, Any]] = []
        for raw_d in (candidate_dates or []):
            if hasattr(raw_d, "strftime"):
                sortable_dates.append((raw_d.strftime("%Y%m%d"), raw_d))
        if not sortable_dates:
            for raw_d in _fo_bhavcopy_candidate_dates():
                sortable_dates.append((raw_d.strftime("%Y%m%d"), raw_d))
        sortable_dates.sort(key=lambda item: item[0], reverse=True)

        ordered_dates: List[Any] = []
        seen_ymd: Set[str] = set()
        for ymd_key, d_obj in sortable_dates:
            if ymd_key not in seen_ymd:
                seen_ymd.add(ymd_key)
                ordered_dates.append(d_obj)

        cand_diag = [
            d.strftime("%Y-%m-%d(%a)") if hasattr(d, "strftime") else str(d)
            for d in ordered_dates
        ]
        print(
            f"[BHAVCOPY_DIAG] start candidates={cand_diag} "
            f"expected_date={_expected_latest_fo_bhavcopy_date()} "
            f"active_date={_FO_BHAVCOPY_ACTIVE_DATE} "
            f"cache_size={len(_FO_BHAVCOPY_CACHE)} loaded_dates={sorted(_FO_BHAVCOPY_LOADED_DATES)}"
        )

        try:
            warmup_resp = await client.get(
                "https://www.nseindia.com/all-reports-derivatives",
                headers=nse_headers,
                follow_redirects=True,
                timeout=10.0,
            )
            print(
                f"[BHAVCOPY_DIAG] warmup url=https://www.nseindia.com/all-reports-derivatives "
                f"status={warmup_resp.status_code} cookies={len(client.cookies)}"
            )
        except Exception as exc:
            print(f"[BHAVCOPY_DIAG] warmup_err={exc}")

        archives_param = json.dumps(
            [
                {
                    "name": "F&O - Bhavcopy (fo.zip)",
                    "type": "archives",
                    "category": "derivatives",
                    "section": "equity",
                }
            ],
            separators=(",", ":"),
        )

        for d in ordered_dates:
            if hasattr(d, "weekday") and d.weekday() >= 5:
                print(f"[BHAVCOPY_DIAG] skip_weekend date={d.strftime('%Y-%m-%d(%a)')}")
                continue

            ymd = d.strftime("%Y%m%d")
            date_iso = d.strftime("%Y-%m-%d")
            date_nse = d.strftime("%d-%b-%Y")

            if _FO_BHAVCOPY_ACTIVE_DATE and _FO_BHAVCOPY_CACHE:
                if date_iso == _FO_BHAVCOPY_ACTIVE_DATE and ymd in _FO_BHAVCOPY_LOADED_DATES:
                    print(
                        f"[BHAVCOPY_DIAG] already_loaded date={date_iso} "
                        f"active_date={_FO_BHAVCOPY_ACTIVE_DATE} cache_size={len(_FO_BHAVCOPY_CACHE)}"
                    )
                    print(
                        f"[BHAVCOPY_ACTIVE] loaded_date={_FO_BHAVCOPY_ACTIVE_DATE} "
                        f"entries={len(_FO_BHAVCOPY_CACHE)}"
                    )
                    loaded_any = True
                    break
                if date_iso < _FO_BHAVCOPY_ACTIVE_DATE:
                    print(
                        f"[BHAVCOPY_DIAG] skip_older_than_active date={date_iso} "
                        f"active_date={_FO_BHAVCOPY_ACTIVE_DATE} cache_size={len(_FO_BHAVCOPY_CACHE)}"
                    )
                    print(
                        f"[BHAVCOPY_ACTIVE] loaded_date={_FO_BHAVCOPY_ACTIVE_DATE} "
                        f"entries={len(_FO_BHAVCOPY_CACHE)}"
                    )
                    loaded_any = True
                    break

            params = {
                "archives": archives_param,
                "date": date_nse,
                "type": "equity",
                "mode": "single",
            }

            try:
                resp = await client.get(
                    "https://www.nseindia.com/api/reports",
                    params=params,
                    headers=nse_headers,
                    follow_redirects=True,
                    timeout=15.0,
                )
                ctype = resp.headers.get("content-type", "")
                first_20 = repr(resp.content[:20]) if resp.content else "b''"
                print(
                    f"[BHAVCOPY_DIAG] api_reports date={date_nse} status={resp.status_code} "
                    f"content_type={ctype!r} bytes={len(resp.content or b'')} first20={first_20}"
                )
                if (
                    resp.status_code != 200
                    or not resp.content
                    or not resp.content.startswith(b"PK")
                ):
                    continue

                with zipfile.ZipFile(io.BytesIO(resp.content)) as zf:
                    csv_names = [n for n in zf.namelist() if n.lower().endswith(".csv")]
                    if not csv_names:
                        print(f"[BHAVCOPY_DIAG] zip_no_csv date={date_nse} files={zf.namelist()[:10]}")
                        continue
                    op_names = [
                        n for n in csv_names if os.path.basename(n).lower().startswith("op")
                    ]
                    fo_names = [
                        n for n in csv_names if os.path.basename(n).lower().startswith("fo")
                    ]
                    other_names = [
                        n for n in csv_names if n not in op_names and n not in fo_names
                    ]
                    target_csvs = fo_names + other_names + op_names
                    parsed_entries: Dict[Tuple[str, str, str, float], Dict[str, Any]] = {}
                    parsed_rows_for_date = 0
                    op_rows_for_date = 0
                    fo_rows_for_date = 0
                    for csv_name in target_csvs:
                        csv_parsed = 0
                        raw_text = zf.read(csv_name).decode("utf-8", errors="ignore")
                        reader = csv.DictReader(io.StringIO(raw_text))
                        for row in reader:
                            norm = {
                                (k or "").strip().upper(): ((v or "").strip() if v is not None else "")
                                for k, v in row.items()
                                if k is not None
                            }

                            contract_str = (
                                norm.get("CONTRACT_D")
                                or norm.get("CONTRACT_DESC")
                                or norm.get("CONTRACT")
                                or ""
                            ).upper()

                            sym = (
                                norm.get("TCKRSYMB")
                                or norm.get("SYMBOL")
                                or norm.get("TKR_SYMB")
                                or norm.get("UNDERLYING")
                                or ""
                            ).strip().upper()
                            inst = (
                                norm.get("FININSTRM")
                                or norm.get("INSTRUMENT")
                                or norm.get("FIN_INSTRM_TP")
                                or ""
                            ).strip().upper()
                            raw_exp = (
                                norm.get("XPRYDT")
                                or norm.get("EXPIRY_DT")
                                or norm.get("EXPIRY")
                                or norm.get("XPRY_DT")
                                or ""
                            ).strip()
                            raw_strike = (
                                norm.get("STRKPRIC")
                                or norm.get("STRIKE_PR")
                                or norm.get("STRIKE")
                                or norm.get("STRK_PRIC")
                                or ""
                            ).strip()
                            opt_type = _normalize_fo_option_type(
                                norm.get("OPTTYP")
                                or norm.get("OPTION_TYP")
                                or norm.get("OPTIONTYPE")
                                or norm.get("OPTN_TP")
                                or ""
                            )

                            if contract_str and (not sym or not opt_type or not raw_strike):
                                m = re.match(
                                    r"^(OPTIDX|OPTSTK|FUTIDX|FUTSTK)\s*([A-Z0-9&-]+?)\s*(\d{2}-?[A-Z]{3}-?\d{4})\s*(CE|PE|XX)\s*([0-9]+(?:\.[0-9]+)?)$",
                                    contract_str,
                                )
                                if m:
                                    inst = inst or m.group(1)
                                    sym = sym or m.group(2)
                                    raw_exp = raw_exp or m.group(3)
                                    opt_type = opt_type or _normalize_fo_option_type(m.group(4))
                                    raw_strike = raw_strike or m.group(5)

                            if opt_type not in {"CE", "PE"}:
                                continue
                            if inst and inst not in {"IDO", "STO", "OPTIDX", "OPTSTK"}:
                                continue
                            if not sym or not raw_strike:
                                continue

                            try:
                                strike_val = float(raw_strike)
                            except ValueError:
                                continue

                            exp_norm = _normalize_fo_expiry(raw_exp)
                            if not exp_norm:
                                continue

                            close_raw = (
                                norm.get("CLOSE_PRIC")
                                or norm.get("CLSPRIC")
                                or norm.get("CLS_PRIC")
                                or norm.get("CLOSE")
                                or ""
                            )
                            settle_raw = (
                                norm.get("SETTLEMENT")
                                or norm.get("SETTL_PR")
                                or norm.get("STTLMNTPRIC")
                                or norm.get("STTLM_PRIC")
                                or ""
                            )
                            ltp_raw = (
                                norm.get("LTP")
                                or norm.get("LAST_PRIC")
                                or norm.get("LAST_PRICE")
                                or norm.get("LAST")
                                or norm.get("LASTP")
                                or ""
                            )

                            ltp_val = None
                            for p_raw in (close_raw, settle_raw, ltp_raw):
                                if p_raw:
                                    try:
                                        p_num = float(p_raw)
                                        if p_num > 0:
                                            ltp_val = p_num
                                            break
                                    except ValueError:
                                        pass
                            if ltp_val is None or ltp_val <= 0:
                                continue

                            oi_raw = norm.get("OI_NO_CON") or norm.get("OPEN_INT") or norm.get("OPNINTRST") or "0"
                            try:
                                oi_val = float(oi_raw)
                            except ValueError:
                                oi_val = 0.0

                            vol_raw = (
                                norm.get("TTLTRDVOL")
                                or norm.get("TRD_NO_CON")
                                or norm.get("VAL_INLAKH")
                                or norm.get("CONTRACTS")
                                or "0"
                            )
                            try:
                                vol_val = int(float(vol_raw))
                            except ValueError:
                                vol_val = 0

                            key = (sym, exp_norm, opt_type, strike_val)
                            parsed_entries[key] = {
                                "ltp": round(float(ltp_val), 2),
                                "oi": oi_val,
                                "volume": vol_val,
                                "as_of": date_iso,
                            }
                            parsed_rows_for_date += 1
                            csv_parsed += 1

                        base_lower = os.path.basename(csv_name).lower()
                        if base_lower.startswith("op"):
                            op_rows_for_date += csv_parsed
                        elif base_lower.startswith("fo"):
                            fo_rows_for_date += csv_parsed
                        print(
                            f"[BHAVCOPY_DIAG] csv_parsed date={date_nse} file={csv_name} "
                            f"rows={csv_parsed} parsed_unique={len(parsed_entries)}"
                        )

                    print(
                        f"[BHAVCOPY_DIAG] date_summary date={date_nse} op_rows={op_rows_for_date} "
                        f"fo_rows={fo_rows_for_date} total_parsed={parsed_rows_for_date} "
                        f"parsed_unique={len(parsed_entries)}"
                    )
                    if parsed_entries and (
                        _FO_BHAVCOPY_ACTIVE_DATE is None
                        or date_iso >= _FO_BHAVCOPY_ACTIVE_DATE
                        or not _FO_BHAVCOPY_CACHE
                    ):
                        _FO_BHAVCOPY_CACHE.clear()
                        _FO_BHAVCOPY_CACHE.update(parsed_entries)
                        _FO_BHAVCOPY_ACTIVE_DATE = date_iso
                        _FO_BHAVCOPY_LOADED_DATES.clear()
                        _FO_BHAVCOPY_LOADED_DATES.add(ymd)
                        loaded_any = True
                        print(
                            f"[BHAVCOPY_ACTIVE] loaded_date={_FO_BHAVCOPY_ACTIVE_DATE} "
                            f"entries={len(_FO_BHAVCOPY_CACHE)}"
                        )
                        break
            except Exception as exc:
                print(f"[BHAVCOPY_DIAG] api_reports_err date={date_nse} err={exc}")
                continue

        print(
            f"[BHAVCOPY_DIAG] done loaded_any={loaded_any} active_date={_FO_BHAVCOPY_ACTIVE_DATE} "
            f"cache_size={len(_FO_BHAVCOPY_CACHE)} loaded_dates={sorted(_FO_BHAVCOPY_LOADED_DATES)}"
        )
        return loaded_any
async def _fetch_bhavcopy_eod_bar(
    meta: Dict[str, Any], now_ist: Optional[datetime] = None
) -> Optional[Dict[str, Any]]:
    current = now_ist or datetime.now(IST)
    sym = str(meta.get("symbol") or "NIFTY").strip().upper()

    cached_bar = _BHAVCOPY_OHLC_CACHE.get(sym)
    if cached_bar and (time.monotonic() - cached_bar[1]) < 1800:
        return dict(cached_bar[0])

    await _ensure_bhavcopy_loaded(current)
    cached_bar = _BHAVCOPY_OHLC_CACHE.get(sym)
    if cached_bar:
        return dict(cached_bar[0])

    # Cloud-safe EOD fallback: Yahoo Finance latest daily bar (works for NIFTY, BANKNIFTY, SENSEX, and all NSE F&O stocks)
    try:
        yf_sym = _to_yfinance_symbol(sym)
        bars = await _fetch_direct_yahoo_candles(yf_sym, "1D")
        if bars:
            last_bar = bars[-1]
            _store_bhavcopy_bar(
                sym,
                str(last_bar["time"])[:10],
                float(last_bar["open"]),
                float(last_bar["high"]),
                float(last_bar["low"]),
                float(last_bar["close"]),
                int(last_bar.get("volume") or 0),
                "YAHOO_EOD_BHAVCOPY",
            )
            stored = _BHAVCOPY_OHLC_CACHE.get(sym)
            if stored:
                return dict(stored[0])
    except Exception:
        pass

    return None


async def _fetch_bhavcopy_spot_price(sym: str, now_ist: Optional[datetime] = None) -> Optional[float]:
    meta = resolve_symbol(sym)
    bar = await _fetch_bhavcopy_eod_bar(meta, now_ist)
    if bar and float(bar.get("close") or 0) > 0:
        return float(bar["close"])
    return None


# Static spot hints below are strictly last-resort fallbacks when live/Bhavcopy/Yahoo quotes are unavailable.
_STOCK_STATIC_SPOT_HINTS: Dict[str, float] = {
    "NIFTY": 25670.0,
    "NIFTY50": 25670.0,
    "NIFTY 50": 25670.0,
    "BANKNIFTY": 52500.0,
    "FINNIFTY": 24800.0,
    "MIDCPNIFTY": 12800.0,
    "NIFTYNXT50": 68500.0,
    "SENSEX": 81500.0,
    "BSESN": 81500.0,
    "^BSESN": 81500.0,
    "INDIAVIX": 14.0,
    "INDIA VIX": 14.0,
    "ITC": 305.0,
    "RELIANCE": 1310.0,
    "HDFCBANK": 1740.0,
    "ICICIBANK": 1320.0,
    "INFY": 1880.0,
    "TCS": 4150.0,
    "SBIN": 830.0,
    "AXISBANK": 1160.0,
    "KOTAKBANK": 1780.0,
    "LT": 3620.0,
    "BHARTIARTL": 1620.0,
    "BAJFINANCE": 7100.0,
    "TATAMOTORS": 790.0,
    "TATASTEEL": 145.0,
    "SUNPHARMA": 1810.0,
    "MARUTI": 11400.0,
    "M&M": 2980.0,
    "NTPC": 365.0,
    "POWERGRID": 325.0,
    "ONGC": 255.0,
    "ADANIENT": 2450.0,
    "ADANIPORTS": 1240.0,
    "HCLTECH": 1860.0,
    "WIPRO": 295.0,
    "TITAN": 3420.0,
    "ASIANPAINT": 2480.0,
    "ULTRACEMCO": 11300.0,
    "JSWSTEEL": 980.0,
    "HINDALCO": 665.0,
    "TRENT": 6400.0,
    "BEL": 305.0,
    "HAL": 4350.0,
}


async def _fetch_google_finance_spot(sym: str) -> Optional[float]:
    """Lightweight Google Finance quote scrape fallback when NSE/Yahoo block datacenter IPs."""
    clean_sym = str(sym or "").strip().upper()
    if not clean_sym:
        return None
    gf_map = {
        "NIFTY": "NIFTY_50:INDEXNSE",
        "NIFTY50": "NIFTY_50:INDEXNSE",
        "NIFTY 50": "NIFTY_50:INDEXNSE",
        "BANKNIFTY": "NIFTY_BANK:INDEXNSE",
        "FINNIFTY": "NIFTY_FIN_SERVICE:INDEXNSE",
        "MIDCPNIFTY": "NIFTY_MID_SELECT:INDEXNSE",
        "NIFTYNXT50": "NIFTY_NEXT_50:INDEXNSE",
        "SENSEX": "SENSEX:INDEXBOM",
        "BSESN": "SENSEX:INDEXBOM",
        "^BSESN": "SENSEX:INDEXBOM",
        "INDIAVIX": "INDIA_VIX:INDEXNSE",
        "INDIA VIX": "INDIA_VIX:INDEXNSE",
    }
    gf_ticker = gf_map.get(clean_sym, f"{clean_sym}:NSE")
    url = f"https://www.google.com/finance/quote/{quote(gf_ticker, safe=':')}"
    client = await get_http_client()
    headers = {
        "User-Agent": (
            "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
            "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36"
        ),
        "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
        "Accept-Language": "en-US,en;q=0.9",
    }
    try:
        resp = await client.get(url, headers=headers, timeout=8.0, follow_redirects=True)
        if resp.status_code != 200 or not resp.text:
            return None
        m = re.search(r'data-last-price="([0-9]+(?:\.[0-9]+)?)"', resp.text)
        if m:
            val = float(m.group(1))
            if val > 0:
                return val
    except Exception:
        pass
    return None


async def _resolve_free_spot_with_source(meta: Dict[str, Any]) -> Tuple[float, str]:
    now_ist = datetime.now(IST)
    sym = str(meta.get("symbol") or "NIFTY").strip().upper()
    cache_key = sym
    default_spot = _STOCK_STATIC_SPOT_HINTS.get(sym, 1200.0)

    # 1) After market close (15:30 IST) through 09:15 IST next morning: prioritize Bhavcopy EOD + Yahoo 1D
    if not is_market_open(now_ist):
        bhav_val = await _fetch_bhavcopy_spot_price(sym, now_ist)
        if bhav_val is not None and bhav_val > 0:
            _LAST_FREE_SPOT_CACHE[cache_key] = (bhav_val, "BHAVCOPY_EOD", time.monotonic())
            return bhav_val, "BHAVCOPY_EOD"

        try:
            bars = await _fetch_yfinance_candles(meta, "1D")
            if bars:
                val = float(bars[-1]["close"])
                if val > 0:
                    _LAST_FREE_SPOT_CACHE[cache_key] = (val, "YAHOO_EOD", time.monotonic())
                    return val, "YAHOO_EOD"
        except Exception:
            pass

        gf_val = await _fetch_google_finance_spot(sym)
        if gf_val is not None and gf_val > 0:
            _LAST_FREE_SPOT_CACHE[cache_key] = (gf_val, "GOOGLE_FINANCE_EOD", time.monotonic())
            return gf_val, "GOOGLE_FINANCE_EOD"

        spot_val = await _fetch_nse_spot_price(sym)
        if spot_val is not None and spot_val > 0:
            _LAST_FREE_SPOT_CACHE[cache_key] = (spot_val, "NSE_BSE_FALLBACK", time.monotonic())
            return spot_val, "NSE_BSE_FALLBACK"

    # 2) Market hours (09:15 - 15:30 IST): NSE/BSE -> Yahoo -> Google Finance -> Bhavcopy prev close
    else:
        spot_val = await _fetch_nse_spot_price(sym)
        if spot_val is not None and spot_val > 0:
            _LAST_FREE_SPOT_CACHE[cache_key] = (spot_val, "NSE_BSE_FEED", time.monotonic())
            return spot_val, "NSE_BSE_FEED"

        try:
            bars = await _fetch_yfinance_candles(meta, "15m")
            if not bars:
                bars = await _fetch_yfinance_candles(meta, "1D")
            if bars:
                val = float(bars[-1]["close"])
                if val > 0:
                    _LAST_FREE_SPOT_CACHE[cache_key] = (val, "YAHOO_FEED", time.monotonic())
                    return val, "YAHOO_FEED"
        except Exception:
            pass

        gf_val = await _fetch_google_finance_spot(sym)
        if gf_val is not None and gf_val > 0:
            _LAST_FREE_SPOT_CACHE[cache_key] = (gf_val, "GOOGLE_FINANCE_FEED", time.monotonic())
            return gf_val, "GOOGLE_FINANCE_FEED"

        bhav_val = await _fetch_bhavcopy_spot_price(sym, now_ist)
        if bhav_val is not None and bhav_val > 0:
            _LAST_FREE_SPOT_CACHE[cache_key] = (bhav_val, "BHAVCOPY_PREV_CLOSE", time.monotonic())
            return bhav_val, "BHAVCOPY_PREV_CLOSE"

    cached = _LAST_FREE_SPOT_CACHE.get(cache_key)
    if cached and cached[0] > 0:
        return cached[0], f"{cached[1]}_CACHED"

    return default_spot, "STATIC_DEFAULT"

async def _resolve_prev_close_price(meta: Dict[str, Any], spot_price: float) -> float:
    spot_val = round(float(spot_price or 0.0), 2)
    if spot_val <= 0:
        return 0.0

    ikey = str(meta.get("instrument_key") or "").strip()
    sym = str(meta.get("symbol") or "NIFTY").strip().upper()

    if resolve_effective_upstox_token() and ikey:
        try:
            u_bars = await _fetch_candles_for_target(meta, "SPOT", ikey, "1D")
            if u_bars and len(u_bars) >= 2:
                last_c = round(float(u_bars[-1]["close"]), 2)
                prev_c = round(float(u_bars[-2]["close"]), 2)
                if prev_c > 0 and abs(prev_c - spot_val) > 1e-6:
                    return prev_c
                if last_c > 0 and abs(last_c - spot_val) > 1e-6:
                    return last_c
        except Exception:
            pass

    try:
        bhav_bar = await _fetch_bhavcopy_eod_bar(meta)
        if bhav_bar and isinstance(bhav_bar, dict):
            raw_prev = (
                bhav_bar.get("prev_close")
                or bhav_bar.get("PREV_CLOSE")
                or bhav_bar.get("prevClose")
            )
            if raw_prev is not None and float(raw_prev) > 0:
                p_val = round(float(raw_prev), 2)
                if abs(p_val - spot_val) > 1e-6:
                    return p_val
    except Exception:
        pass

    try:
        bars = await _fetch_yfinance_candles(meta, "1D")
        if bars and len(bars) >= 2:
            last_c = round(float(bars[-1]["close"]), 2)
            prev_c = round(float(bars[-2]["close"]), 2)
            if abs(last_c - spot_val) <= max(2.0, spot_val * 0.01) and prev_c > 0 and abs(prev_c - spot_val) > 1e-6:
                return prev_c
            if prev_c > 0 and abs(prev_c - spot_val) > 1e-6:
                return prev_c
            if last_c > 0 and abs(last_c - spot_val) > 1e-6:
                return last_c
    except Exception:
        pass

    try:
        yf_sym = _to_yfinance_symbol(sym)
        raw_bars = await _fetch_direct_yahoo_candles(yf_sym, "1D")
        if raw_bars and len(raw_bars) >= 2:
            prev_c = round(float(raw_bars[-2]["close"]), 2)
            if prev_c > 0 and abs(prev_c - spot_val) > 1e-6:
                return prev_c
    except Exception:
        pass

    return spot_val
async def _resolve_free_spot_price(meta: Dict[str, Any]) -> float:
    spot_val, _ = await _resolve_free_spot_with_source(meta)
    return spot_val


async def _build_free_option_chain_fallback(
    symbol: str, expiry: Optional[str] = None, auth_fallback: bool = True
) -> Dict[str, Any]:
    meta = resolve_symbol(symbol)
    now_ist = datetime.now(IST)
    expiries = _get_default_expiries(now_ist=now_ist, symbol=symbol, meta=meta)
    if expiries:
        fallback_next_expiry = expiries[0]
    else:
        curr_date = now_ist.date()
        sym_key = str(meta.get("symbol") or symbol or "NIFTY").strip().upper()
        target_wd = 1 if sym_key in {"NIFTY", "^NSEI"} else 3
        days_ahead = (target_wd - curr_date.weekday()) % 7
        fallback_next_expiry = (curr_date + timedelta(days=days_ahead)).strftime("%Y-%m-%d")
    chosen_expiry = expiry if (expiry and expiry in expiries) else fallback_next_expiry
    spot_price, free_spot_source = await _resolve_free_spot_with_source(meta)
    seg = str(meta.get("segment") or "STOCK").upper()
    sym_upper = str(meta.get("symbol") or symbol or "").upper()
    configured_step = float(meta.get("strike_step") or 0)

    if seg == "INDEX":
        if configured_step > 0:
            fallback_step = configured_step
        elif sym_upper in {"BANKNIFTY", "SENSEX"}:
            fallback_step = 100.0
        elif sym_upper == "MIDCPNIFTY":
            fallback_step = 25.0
        else:
            fallback_step = 50.0
    else:
        if spot_price <= 250:
            fallback_step = 2.5
        elif spot_price <= 500:
            fallback_step = 5.0
        elif spot_price <= 1000:
            fallback_step = 10.0
        elif spot_price <= 2500:
            fallback_step = 20.0
        else:
            fallback_step = 50.0
    fo_stale = _is_fo_bhavcopy_stale(now_ist)
    recheck_due = (
        time.monotonic() - _FO_BHAVCOPY_LAST_CHECK_MONO
    ) >= _FO_BHAVCOPY_RECHECK_INTERVAL_SEC
    if not _FO_BHAVCOPY_CACHE or (fo_stale and recheck_due):
        try:
            cand_dates = _fo_bhavcopy_candidate_dates(now_ist)
            nse_hdrs = {
                "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36",
                "Accept": "*/*",
                "Referer": "https://www.nseindia.com/all-reports-derivatives",
            }
            async with httpx.AsyncClient(follow_redirects=True, timeout=8.0) as nse_client:
                await asyncio.wait_for(
                    _bulk_load_nse_fo_bhavcopy(nse_client, nse_hdrs, cand_dates),
                    timeout=10.0,
                )
        except Exception as exc:
            print(f"[FREE_OC_BHAVCOPY_ERR] err={exc}")

    today_str = now_ist.date().strftime("%Y-%m-%d")
    bhav_expiries = sorted(
        {
            str(k_exp)
            for (k_sym, k_exp, _, _) in _FO_BHAVCOPY_CACHE.keys()
            if k_sym == sym_upper and str(k_exp) >= today_str
        }
    )
    if bhav_expiries:
        expiries = bhav_expiries
        chosen_expiry = (
            expiry if (expiry and expiry in expiries) else expiries[0]
        )

    exp_norm = _normalize_fo_expiry(chosen_expiry)
    bhav_strikes = sorted(
        {
            round(float(k_str), 2)
            for (k_sym, k_exp, _, k_str) in _FO_BHAVCOPY_CACHE.keys()
            if k_sym == sym_upper and str(k_exp) == exp_norm
        }
    )
    if not bhav_strikes and exp_norm:
        bhav_strikes = sorted(
            {
                round(float(k_str), 2)
                for (k_sym, k_exp, _, k_str) in _FO_BHAVCOPY_CACHE.keys()
                if k_sym == sym_upper
                and (exp_norm in str(k_exp) or str(k_exp) in exp_norm)
            }
        )

    if bhav_strikes:
        atm_idx = min(
            range(len(bhav_strikes)),
            key=lambda idx: abs(bhav_strikes[idx] - spot_price),
        )
        atm = bhav_strikes[atm_idx]
        window_size = 19  # ~17-21 strikes centered on ATM
        half_window = window_size // 2
        start_idx = max(0, atm_idx - half_window)
        end_idx = min(len(bhav_strikes), start_idx + window_size)
        if end_idx - start_idx < window_size and start_idx > 0:
            start_idx = max(0, end_idx - window_size)
        strike_list = bhav_strikes[start_idx:end_idx]

        atm_diffs = [
            round(strike_list[i + 1] - strike_list[i], 2)
            for i in range(len(strike_list) - 1)
            if (strike_list[i + 1] - strike_list[i]) > 0.01
        ]
        if not atm_diffs and len(bhav_strikes) >= 2:
            atm_diffs = [
                round(bhav_strikes[i + 1] - bhav_strikes[i], 2)
                for i in range(len(bhav_strikes) - 1)
                if (bhav_strikes[i + 1] - bhav_strikes[i]) > 0.01
            ]

        if (
            seg == "INDEX"
            and sym_upper in {"NIFTY", "BANKNIFTY", "FINNIFTY", "MIDCPNIFTY", "SENSEX"}
            and configured_step > 0
        ):
            step = configured_step
        elif atm_diffs:
            step = min(atm_diffs)
        else:
            step = fallback_step
    else:
        step = fallback_step
        atm = round(spot_price / step) * step
        strike_list = [round(atm + offset * step, 2) for offset in range(-8, 9)]

    rows: List[Dict[str, Any]] = []
    total_ce_oi = 0.0
    total_pe_oi = 0.0
    ce_bhav_hits = 0
    pe_bhav_hits = 0
    ce_synth_hits = 0
    pe_synth_hits = 0

    for strike in strike_list:

        fo_ce = _FO_BHAVCOPY_CACHE.get((sym_upper, exp_norm, "CE", float(strike)))
        fo_pe = _FO_BHAVCOPY_CACHE.get((sym_upper, exp_norm, "PE", float(strike)))
        if not fo_ce:
            for (k_sym, k_exp, k_opt, k_str), k_val in _FO_BHAVCOPY_CACHE.items():
                if (
                    k_sym == sym_upper
                    and k_opt == "CE"
                    and abs(float(k_str) - float(strike)) < 0.01
                    and (exp_norm in str(k_exp) or str(k_exp) in exp_norm)
                ):
                    fo_ce = k_val
                    break
        if not fo_pe:
            for (k_sym, k_exp, k_opt, k_str), k_val in _FO_BHAVCOPY_CACHE.items():
                if (
                    k_sym == sym_upper
                    and k_opt == "PE"
                    and abs(float(k_str) - float(strike)) < 0.01
                    and (exp_norm in str(k_exp) or str(k_exp) in exp_norm)
                ):
                    fo_pe = k_val
                    break

        has_bhav_ce = bool(fo_ce and float(fo_ce.get("ltp") or 0) > 0)
        has_bhav_pe = bool(fo_pe and float(fo_pe.get("ltp") or 0) > 0)
        if has_bhav_ce:
            ce_bhav_hits += 1
        else:
            ce_synth_hits += 1
        if has_bhav_pe:
            pe_bhav_hits += 1
        else:
            pe_synth_hits += 1

        ce_ltp = round(float(fo_ce["ltp"]), 2) if has_bhav_ce else None
        pe_ltp = round(float(fo_pe["ltp"]), 2) if has_bhav_pe else None

        if ce_ltp is None or pe_ltp is None:
            dist = abs(spot_price - strike)
            intrinsic_ce = max(0.0, spot_price - strike)
            intrinsic_pe = max(0.0, strike - spot_price)

            iv_factor = 1.0
            time_decay = math.exp(-((dist / max(step * 5.5, 1.0)) ** 2))

            base_tv = step * 1.18 * iv_factor * time_decay
            ce_skew = 1.05 if strike <= spot_price else (1.92 * math.exp(-max(0.0, strike - spot_price) / (step * 5.2)))
            pe_skew = 1.62 if strike <= spot_price else (1.62 + max(0.0, strike - spot_price) / (step * 2.15))

            ce_tv = max(5.0, base_tv * ce_skew)
            pe_tv = max(5.0, base_tv * pe_skew)

            if ce_ltp is None:
                ce_ltp = round(intrinsic_ce + ce_tv, 2)
            if pe_ltp is None:
                pe_ltp = round(intrinsic_pe + pe_tv, 2)

        ce_oi = float(
            int(
                max(
                    50_000,
                    3_500_000
                    * math.exp(-((strike - (atm + step * 2)) / max(step * 5.0, 1.0)) ** 2),
                )
            )
        )
        pe_oi = float(
            int(
                max(
                    50_000,
                    3_500_000
                    * math.exp(-((strike - (atm - step * 2)) / max(step * 5.0, 1.0)) ** 2),
                )
            )
        )
        ce_prev = ce_oi * 0.92
        pe_prev = pe_oi * 0.91

        if fo_ce and float(fo_ce.get("oi") or 0) > 0:
            ce_oi = float(fo_ce["oi"])
            ce_prev = ce_oi * 0.92

        if fo_pe and float(fo_pe.get("oi") or 0) > 0:
            pe_oi = float(fo_pe["oi"])
            pe_prev = pe_oi * 0.91

        total_ce_oi += ce_oi
        total_pe_oi += pe_oi

        ce_vol = int(fo_ce["volume"]) if (fo_ce and int(fo_ce.get("volume") or 0) > 0) else int(ce_oi * 0.35)
        pe_vol = int(fo_pe["volume"]) if (fo_pe and int(fo_pe.get("volume") or 0) > 0) else int(pe_oi * 0.35)

        rows.append(
            {
                "strike": strike,
                "call": {
                    "instrument_key": "",
                    "ltp": ce_ltp,
                    "close": ce_ltp,
                    "oi": ce_oi,
                    "oi_lakhs": round(ce_oi / 100000.0, 2),
                    "oi_change": round(ce_oi - ce_prev, 2),
                    "oi_change_pct": 8.7,
                    "volume": ce_vol,
                    "iv": 14.2,
                    "delta": 0.5,
                    "theta": -12.5,
                    "gamma": 0.0012,
                    "vega": 11.4,
                    "bid": round(max(0.05, ce_ltp - 0.25), 2),
                    "ask": round(ce_ltp + 0.25, 2),
                },
                "put": {
                    "instrument_key": "",
                    "ltp": pe_ltp,
                    "close": pe_ltp,
                    "oi": pe_oi,
                    "oi_lakhs": round(pe_oi / 100000.0, 2),
                    "oi_change": round(pe_oi - pe_prev, 2),
                    "oi_change_pct": 9.89,
                    "volume": pe_vol,
                    "iv": 14.6,
                    "delta": -0.5,
                    "theta": -12.1,
                    "gamma": 0.0012,
                    "vega": 11.4,
                    "bid": round(max(0.05, pe_ltp - 0.25), 2),
                    "ask": round(pe_ltp + 0.25, 2),
                },
                "is_preview_estimated": not (has_bhav_ce and has_bhav_pe),
                "source_mode": "EOD_PREVIEW",
            }
        )

    sym_expiries = sorted(
        {str(k_exp) for (k_sym, k_exp, _, _) in _FO_BHAVCOPY_CACHE.keys() if k_sym == sym_upper}
    )[:6]
    sym_sample_keys = [
        f"{k[0]}|{k[1]}|{k[2]}|{k[3]}"
        for k in _FO_BHAVCOPY_CACHE.keys()
        if k[0] == sym_upper
    ][:5]
    global_sample_keys = [
        f"{k[0]}|{k[1]}|{k[2]}|{k[3]}"
        for k in list(_FO_BHAVCOPY_CACHE.keys())[:5]
    ]
    resolved_step_out: Any = (
        int(step) if float(step).is_integer() else round(float(step), 2)
    )
    print(
        f"[OC_MATCH_DIAG] req_symbol={symbol!r} norm_symbol={sym_upper!r} "
        f"req_expiry={expiry!r} chosen_expiry={chosen_expiry!r} exp_norm={exp_norm!r} "
        f"bhavcopy_date={_FO_BHAVCOPY_ACTIVE_DATE!r} cache_size={len(_FO_BHAVCOPY_CACHE)} "
        f"bhav_strikes={len(bhav_strikes)} strike_step={resolved_step_out} rows={len(rows)} "
        f"sym_expiries={sym_expiries} sym_sample_keys={sym_sample_keys} "
        f"global_sample_keys={global_sample_keys} "
        f"ce_bhav={ce_bhav_hits} ce_synth={ce_synth_hits} "
        f"pe_bhav={pe_bhav_hits} pe_synth={pe_synth_hits}"
    )

    prev_close_val = await _resolve_prev_close_price(meta, spot_price)
    price_change_val = round(spot_price - prev_close_val, 2)
    price_change_pct_val = (
        round((price_change_val / prev_close_val) * 100.0, 2)
        if prev_close_val > 0
        else 0.0
    )
    pcr = round(total_pe_oi / total_ce_oi, 2) if total_ce_oi > 0 else 1.0

    india_vix_val: Optional[float] = None
    vix_prev_close_val: Optional[float] = None
    vix_change_pct_val: Optional[float] = None
    try:
        vix_meta = resolve_symbol("INDIAVIX")
        vix_spot, vix_source = await _resolve_free_spot_with_source(vix_meta)
        if vix_spot and float(vix_spot) > 0 and vix_source != "STATIC_DEFAULT":
            india_vix_val = round(float(vix_spot), 2)
            vix_prev = await _resolve_prev_close_price(vix_meta, india_vix_val)
            if vix_prev and float(vix_prev) > 0:
                vix_prev_close_val = round(float(vix_prev), 2)
                vix_change_pct_val = round(
                    ((india_vix_val - vix_prev_close_val) / vix_prev_close_val) * 100.0,
                    2,
                )
    except Exception as exc:
        print(f"[FREE_OC_VIX_ERR] err={repr(exc)}")

    atm_iv_val = _compute_atm_iv(rows, float(spot_price))
    ivp_val = _record_and_compute_ivp(meta["symbol"], atm_iv_val, now_ist=now_ist)

    return {
        "source": free_spot_source,
        "spot_source": free_spot_source,
        "feed_status": "GREEN_DELAYED",
        "delayed_feed": True,
        "oi_estimated": True,
        "fallback_used": True,
        "auth_fallback": auth_fallback,
        "symbol": meta["symbol"],
        "instrument_key": meta["instrument_key"],
        "fut_instrument_key": None,
        "spot_price": round(spot_price, 2),
        "prev_close": prev_close_val,
        "price_change": price_change_val,
        "price_change_pct": price_change_pct_val,
        "underlying_spot_price": round(spot_price, 2),
        "fut_price": None,
        "expiry": chosen_expiry,
        "expiries": expiries,
        "lot_size": meta["lot_size"],
        "strike_step": resolved_step_out,
        "pcr": pcr,
        "india_vix": india_vix_val,
        "vix_prev_close": vix_prev_close_val,
        "vix_change_pct": vix_change_pct_val,
        "atm_iv": atm_iv_val,
        "ivp": ivp_val,
        "bhavcopy_date": _FO_BHAVCOPY_ACTIVE_DATE,
        "market_open": is_market_open(now_ist),
        "timestamp": now_ist.isoformat(),
        "rows": rows,
    }


async def build_live_option_chain(
    symbol: str, expiry: Optional[str] = None
) -> Dict[str, Any]:
    meta = resolve_symbol(symbol)
    instrument_key = meta["instrument_key"]
    client = await get_http_client()

    chosen_expiry, all_expiries, expiry_contracts = await resolve_symbol_expiries(
        client, instrument_key, expiry
    )
    chain_resp = await fetch_upstox_get(
        client,
        "/option/chain",
        params={"instrument_key": instrument_key, "expiry_date": chosen_expiry},
    )

    raw_rows = chain_resp.get("data", [])
    if not raw_rows:
        raise HTTPException(
            status_code=404,
            detail=f"Upstox returned empty option chain for {meta['symbol']} ({chosen_expiry})",
        )

    chain_spot = float(raw_rows[0].get("underlying_spot_price") or 0.0)
    (spot_price, fut_price, fut_instrument_key), vix_quote = await asyncio.gather(
        fetch_live_spot_and_fut(client, meta, expiry_contracts, chain_spot),
        fetch_live_india_vix(client),
    )

    pcr = float(raw_rows[0].get("pcr") or 0.0)
    strikes_out: List[Dict[str, Any]] = []
    total_ce_oi = 0.0
    total_pe_oi = 0.0

    for row in raw_rows:
        strike = float(row.get("strike_price", 0))
        ce = row.get("call_options") or {}
        pe = row.get("put_options") or {}

        ce_mkt = ce.get("market_data") or {}
        pe_mkt = pe.get("market_data") or {}
        ce_grk = ce.get("option_greeks") or {}
        pe_grk = pe.get("option_greeks") or {}

        ce_oi = float(ce_mkt.get("oi") or 0)
        ce_prev_oi = float(ce_mkt.get("prev_oi") or 0)
        pe_oi = float(pe_mkt.get("oi") or 0)
        pe_prev_oi = float(pe_mkt.get("prev_oi") or 0)

        total_ce_oi += ce_oi
        total_pe_oi += pe_oi

        ce_oi_chg = ce_oi - ce_prev_oi
        pe_oi_chg = pe_oi - pe_prev_oi

        strikes_out.append(
            {
                "strike": strike,
                "call": {
                    "instrument_key": ce.get("instrument_key", ""),
                    "ltp": float(ce_mkt.get("ltp") or 0),
                    "close": float(ce_mkt.get("close_price") or 0),
                    "oi": ce_oi,
                    "oi_lakhs": round(ce_oi / 100000.0, 2),
                    "oi_change": ce_oi_chg,
                    "oi_change_pct": (
                        round((ce_oi_chg / ce_prev_oi) * 100, 2) if ce_prev_oi else 0.0
                    ),
                    "volume": int(ce_mkt.get("volume") or 0),
                    "iv": round(float(ce_grk.get("iv") or 0), 2),
                    "delta": round(float(ce_grk.get("delta") or 0), 4),
                    "theta": round(float(ce_grk.get("theta") or 0), 4),
                    "gamma": round(float(ce_grk.get("gamma") or 0), 5),
                    "vega": round(float(ce_grk.get("vega") or 0), 4),
                    "bid": float(ce_mkt.get("bid_price") or 0),
                    "ask": float(ce_mkt.get("ask_price") or 0),
                },
                "put": {
                    "instrument_key": pe.get("instrument_key", ""),
                    "ltp": float(pe_mkt.get("ltp") or 0),
                    "close": float(pe_mkt.get("close_price") or 0),
                    "oi": pe_oi,
                    "oi_lakhs": round(pe_oi / 100000.0, 2),
                    "oi_change": pe_oi_chg,
                    "oi_change_pct": (
                        round((pe_oi_chg / pe_prev_oi) * 100, 2) if pe_prev_oi else 0.0
                    ),
                    "volume": int(pe_mkt.get("volume") or 0),
                    "iv": round(float(pe_grk.get("iv") or 0), 2),
                    "delta": round(float(pe_grk.get("delta") or 0), 4),
                    "theta": round(float(pe_grk.get("theta") or 0), 4),
                    "gamma": round(float(pe_grk.get("gamma") or 0), 5),
                    "vega": round(float(pe_grk.get("vega") or 0), 4),
                    "bid": float(pe_mkt.get("bid_price") or 0),
                    "ask": float(pe_mkt.get("ask_price") or 0),
                },
            }
        )

    strikes_out.sort(key=lambda r: r["strike"])

    if total_ce_oi > 0:
        pcr = round(total_pe_oi / total_ce_oi, 2)

    now_ist = datetime.now(IST)
    market_open_flag = is_market_open(now_ist)
    live_prev_close = await _resolve_prev_close_price(meta, float(spot_price))
    live_price_change = round(float(spot_price) - live_prev_close, 2)
    live_price_change_pct = (
        round((live_price_change / live_prev_close) * 100.0, 2)
        if live_prev_close > 0
        else 0.0
    )
    atm_iv = _compute_atm_iv(strikes_out, float(spot_price))
    ivp = _record_and_compute_ivp(meta["symbol"], atm_iv, now_ist=now_ist)

    result = {
        "source": "UPSTOX_LIVE",
        "symbol": meta["symbol"],
        "instrument_key": instrument_key,
        "fut_instrument_key": fut_instrument_key,
        "spot_price": spot_price,
        "prev_close": live_prev_close,
        "price_change": live_price_change,
        "price_change_pct": live_price_change_pct,
        "underlying_spot_price": spot_price,
        "fut_price": fut_price,
        "expiry": chosen_expiry,
        "expiries": all_expiries,
        "lot_size": meta["lot_size"],
        "strike_step": meta["strike_step"],
        "pcr": pcr,
        "india_vix": vix_quote.get("vix_ltp"),
        "vix_prev_close": vix_quote.get("vix_prev_close"),
        "vix_change_pct": vix_quote.get("vix_change_pct"),
        "atm_iv": atm_iv,
        "ivp": ivp,
        "market_open": market_open_flag,
        "timestamp": now_ist.isoformat(),
        "rows": strikes_out,
    }

    if meta["segment"] == "INDEX" and market_open_flag:
        await evaluate_oi_drops(result)

    return result


async def background_index_oi_scanner() -> None:
    """Scans all F&O indices during NSE market hours (09:15 - 15:30 IST)."""
    while True:
        now_ist = datetime.now(IST)
        token = os.getenv("UPSTOX_ACCESS_TOKEN", "").strip() or UPSTOX_ACCESS_TOKEN
        if token and is_market_open(now_ist):
            for idx_meta in FNO_INDICES:
                if not is_market_open():
                    break
                try:
                    await build_live_option_chain(
                        symbol=idx_meta["symbol"], expiry=None
                    )
                except Exception:
                    pass
                await asyncio.sleep(0.8)
            await asyncio.sleep(4.0)
        else:
            await asyncio.sleep(15.0)


async def _warmup_scanner_daily_cache() -> None:
    await asyncio.sleep(4.0)
    await sync_fno_stocks_from_upstox(force=False)
    token = os.getenv("UPSTOX_ACCESS_TOKEN", "").strip() or UPSTOX_ACCESS_TOKEN
    if not token:
        return
    warm_universe = FNO_INDICES + FNO_STOCKS
    sem = asyncio.Semaphore(WARMUP_CONCURRENCY)
    auth_aborted = False

    async def _warm_tf(tf_label: str, pace_sleep: float) -> int:
        nonlocal auth_aborted
        warmed = 0
        norm_tf = _normalize_tf(tf_label)

        async def _one(meta: Dict[str, Any]) -> None:
            nonlocal auth_aborted, warmed
            if auth_aborted:
                return
            while _ACTIVE_SCANNER_RUNS > 0 and not auth_aborted:
                await asyncio.sleep(1.0)
            now_ts = time.monotonic()
            if now_ts < _UPSTOX_COOLDOWN_UNTIL:
                await asyncio.sleep(min(8.0, (_UPSTOX_COOLDOWN_UNTIL - now_ts) + 0.25))

            if _has_fresh_scanner_cache(meta, norm_tf):
                warmed += 1
                return

            async with sem:
                if auth_aborted:
                    return
                while _ACTIVE_SCANNER_RUNS > 0 and not auth_aborted:
                    await asyncio.sleep(1.0)
                now_ts = time.monotonic()
                if now_ts < _UPSTOX_COOLDOWN_UNTIL:
                    await asyncio.sleep(min(8.0, (_UPSTOX_COOLDOWN_UNTIL - now_ts) + 0.25))
                try:
                    bars = await _get_cached_candles(
                        meta, norm_tf, allow_live=True, allow_stale_on_error=False
                    )
                    if bars:
                        warmed += 1
                except Exception as exc:
                    if _is_auth_error(exc):
                        auth_aborted = True
                        return
                    if _is_rate_limit_error(exc):
                        await asyncio.sleep(3.5)
                await asyncio.sleep(pace_sleep)

        await asyncio.gather(*[_one(item) for item in warm_universe])
        return warmed

    done_1d = await _warm_tf("1D", 0.30)
    print(f"SCANNER_WARMUP_DONE: {done_1d}/{len(warm_universe)} symbols cached for 1D.")
    if auth_aborted:
        return
    await asyncio.sleep(2.0)
    done_15m = await _warm_tf("15m", 0.22)
    print(f"SCANNER_15M_WARMUP_DONE: {done_15m}/{len(warm_universe)} symbols cached for 15m.")


@app.get("/health")
def health_check(
    x_upstox_token: Optional[str] = Header(default=None, alias="X-Upstox-Token"),
    x_upstox_session: Optional[str] = Header(default=None, alias="X-Upstox-Session"),
):
    now_ist = datetime.now(IST)
    token_present = bool(resolve_effective_upstox_token(x_upstox_token or x_upstox_session))
    oauth_configured = bool(
        os.getenv("UPSTOX_API_KEY", "").strip()
        and os.getenv("UPSTOX_API_SECRET", "").strip()
        and os.getenv("UPSTOX_REDIRECT_URI", "").strip()
    )
    return {
        "status": "ok",
        "mode": "UPSTOX_LIVE" if token_present else "FREE_PREVIEW",
        "token_configured": token_present,
        "oauth_configured": oauth_configured,
        "free_preview_available": yf is not None,
        "fno_stocks_count": len(FNO_STOCKS),
        "dynamic_sync_active": _FNO_SYNC_SUCCESS,
        "market_open": is_market_open(now_ist),
        "oi_scanner_active": is_market_open(now_ist),
        "timestamp": now_ist.isoformat(),
    }


@app.get("/api/auth/upstox/login")
def upstox_oauth_login(
    state: Optional[str] = Query(None),
    redirect: bool = Query(False),
):
    validated_state = _validate_state_input(state)
    api_key = os.getenv("UPSTOX_API_KEY", "").strip()
    redirect_uri = os.getenv("UPSTOX_REDIRECT_URI", "").strip()
    if not api_key or not redirect_uri:
        raise HTTPException(
            status_code=500,
            detail="OAuth configuration is unavailable",
        )
    params: Dict[str, str] = {
        "response_type": "code",
        "client_id": api_key,
        "redirect_uri": redirect_uri,
    }
    if validated_state:
        params["state"] = validated_state
    auth_url = f"{UPSTOX_OAUTH_DIALOG_URL}?{urlencode(params)}"
    if redirect:
        return RedirectResponse(url=auth_url, status_code=302, headers={"Cache-Control": "no-store"})
    return {
        "auth_url": auth_url,
        "redirect_uri": redirect_uri,
    }


@app.get("/api/auth/upstox/callback")
async def upstox_oauth_callback(
    code: Optional[str] = Query(None),
    error: Optional[str] = Query(None),
    error_description: Optional[str] = Query(None),
    state: Optional[str] = Query(None),
):
    frontend_url = _resolve_frontend_url()
    validated_state: Optional[str] = None
    try:
        validated_state = _validate_state_input(state)
    except HTTPException:
        return RedirectResponse(
            url=f"{frontend_url}/#upstox_auth_error={quote('Invalid OAuth state parameter', safe='')}",
            status_code=302,
            headers={"Cache-Control": "no-store"},
        )

    if error:
        err_msg = str(error_description or error).strip()[:160]
        return RedirectResponse(
            url=f"{frontend_url}/#upstox_auth_error={quote(err_msg, safe='')}",
            status_code=302,
            headers={"Cache-Control": "no-store"},
        )
    clean_code = str(code or "").strip()
    if not clean_code or len(clean_code) > 512:
        return RedirectResponse(
            url=f"{frontend_url}/#upstox_auth_error={quote('Invalid or missing authorization code', safe='')}",
            status_code=302,
            headers={"Cache-Control": "no-store"},
        )

    api_key = os.getenv("UPSTOX_API_KEY", "").strip()
    api_secret = os.getenv("UPSTOX_API_SECRET", "").strip()
    redirect_uri = os.getenv("UPSTOX_REDIRECT_URI", "").strip()
    if not api_key or not api_secret or not redirect_uri:
        raise HTTPException(
            status_code=500,
            detail="OAuth configuration is unavailable",
        )

    try:
        client = await get_http_client()
        token_resp = await client.post(
            UPSTOX_OAUTH_TOKEN_URL,
            headers={
                "Accept": "application/json",
                "Content-Type": "application/x-www-form-urlencoded",
            },
            data={
                "code": clean_code,
                "client_id": api_key,
                "client_secret": api_secret,
                "redirect_uri": redirect_uri,
                "grant_type": "authorization_code",
            },
            timeout=22.0,
        )
    except Exception as exc:
        print(f"[UPSTOX_OAUTH_CALLBACK_NET_ERR] type={type(exc).__name__}")
        return RedirectResponse(
            url=f"{frontend_url}/#upstox_auth_error={quote('Failed to reach Upstox token endpoint', safe='')}",
            status_code=302,
            headers={"Cache-Control": "no-store"},
        )

    if token_resp.status_code != 200:
        print(f"[UPSTOX_OAUTH_CALLBACK_FAIL] status={token_resp.status_code}")
        return RedirectResponse(
            url=f"{frontend_url}/#upstox_auth_error={quote(f'Upstox token exchange failed ({token_resp.status_code})', safe='')}",
            status_code=302,
            headers={"Cache-Control": "no-store"},
        )

    try:
        token_payload = token_resp.json()
    except Exception:
        token_payload = {}

    access_token = str(token_payload.get("access_token") or "").strip()
    if not access_token:
        return RedirectResponse(
            url=f"{frontend_url}/#upstox_auth_error={quote('Upstox did not return an access token', safe='')}",
            status_code=302,
            headers={"Cache-Control": "no-store"},
        )

    exchange_code = _issue_exchange_code(access_token)
    fragment = f"upstox_code={quote(exchange_code, safe='')}"
    if validated_state:
        fragment += f"&state={quote(validated_state, safe='')}"
    return RedirectResponse(
        url=f"{frontend_url}/#{fragment}",
        status_code=302,
        headers={"Cache-Control": "no-store"},
    )


class SessionExchangeRequest(BaseModel):
    code: Optional[str] = Field(None, max_length=128)
    token: Optional[str] = Field(None, max_length=4096)


@app.post("/api/auth/session/exchange")
def exchange_auth_session(req: SessionExchangeRequest):
    access_token = ""
    if req.code and str(req.code).strip():
        access_token = _consume_exchange_code(str(req.code).strip())
        if not access_token:
            raise HTTPException(status_code=401, detail="Invalid or expired authorization exchange code")
    elif req.token and str(req.token).strip():
        tok_raw = str(req.token).strip()
        if tok_raw.lower().startswith("bearer "):
            tok_raw = tok_raw[7:].strip()
        tok_raw = _sanitize_bearer_token(tok_raw)
        if not tok_raw:
            raise HTTPException(status_code=400, detail="Invalid token format")
        if tok_raw.startswith("oc_sess_"):
            access_token = _resolve_session_token(tok_raw)
            if not access_token:
                raise HTTPException(status_code=401, detail="Invalid or expired session")
        else:
            access_token = tok_raw
    else:
        raise HTTPException(status_code=400, detail="Missing exchange code or token")

    session_id, expires_in = _create_user_session(access_token)
    resp = JSONResponse(
        status_code=200,
        content={
            "session_id": session_id,
            "token_type": "Session",
            "expires_in": expires_in,
        },
        headers={"Cache-Control": "no-store", "Pragma": "no-cache"},
    )
    resp.set_cookie(
        key=_SESSION_COOKIE_NAME,
        value=session_id,
        max_age=expires_in,
        httponly=True,
        secure=True,
        samesite="none",
        path="/",
    )
    return resp


@app.post("/api/auth/logout")
def logout_auth_session(
    request: Request,
    x_upstox_session: Optional[str] = Header(default=None, alias="X-Upstox-Session"),
    x_upstox_token: Optional[str] = Header(default=None, alias="X-Upstox-Token"),
):
    revoked = False
    for cand in (
        x_upstox_session,
        x_upstox_token,
        request.headers.get("authorization"),
        request.cookies.get(_SESSION_COOKIE_NAME),
    ):
        if cand and str(cand).strip():
            clean = str(cand).strip()
            if clean.lower().startswith("bearer "):
                clean = clean[7:].strip()
            if _revoke_user_session(clean):
                revoked = True
    resp = JSONResponse(
        status_code=200,
        content={"status": "ok", "revoked": revoked},
        headers={"Cache-Control": "no-store", "Pragma": "no-cache"},
    )
    resp.delete_cookie(key=_SESSION_COOKIE_NAME, path="/", samesite="none", secure=True)
    return resp


@app.get("/api/symbols")
@app.get("/symbols")
@app.get("/api/instruments")
@app.get("/instruments")
async def get_symbols(force: bool = Query(False)):
    await sync_fno_stocks_from_upstox(force=force)
    return {
        "indices": FNO_INDICES,
        "stocks": FNO_STOCKS,
        "all": FNO_INDICES + FNO_STOCKS,
    }


@app.get("/api/fno-stocks")
async def get_fno_stocks(force: bool = Query(False)):
    await sync_fno_stocks_from_upstox(force=force)
    return {
        "stocks": FNO_STOCKS,
        "count": len(FNO_STOCKS),
        "dynamic_sync_active": _FNO_SYNC_SUCCESS,
    }


@app.get("/api/expiries")
@app.get("/expiries")
async def get_expiries(
    symbol: str = Query("NIFTY"),
    x_upstox_token: Optional[str] = Header(default=None, alias="X-Upstox-Token"),
    x_upstox_session: Optional[str] = Header(default=None, alias="X-Upstox-Session"),
):
    clean_symbol = _validate_symbol_input(symbol)
    effective_tok = resolve_effective_upstox_token(x_upstox_token or x_upstox_session)
    ctx_reset = _UPSTOX_TOKEN_CTX.set(effective_tok or None)
    try:
        meta = resolve_symbol(clean_symbol)
        if not effective_tok:
            exps = _get_default_expiries(symbol=clean_symbol, meta=meta)
            return {
                "symbol": meta["symbol"],
                "expiry": exps[0],
                "expiries": exps,
                "source": "FREE_PREVIEW",
            }
        try:
            client = await get_http_client()
            chosen, all_expiries, _ = await resolve_symbol_expiries(
                client, meta["instrument_key"], None
            )
            return {
                "symbol": meta["symbol"],
                "expiry": chosen,
                "expiries": all_expiries,
                "source": "UPSTOX_LIVE",
            }
        except Exception as exc:
            if _is_auth_error(exc):
                exps = _get_default_expiries(symbol=clean_symbol, meta=meta)
                return {
                    "symbol": meta["symbol"],
                    "expiry": exps[0],
                    "expiries": exps,
                    "source": "FREE_PREVIEW",
                    "auth_fallback": True,
                }
            raise
    finally:
        _UPSTOX_TOKEN_CTX.reset(ctx_reset)


@app.get("/api/oi-alerts")
def get_oi_alerts(
    min_drop: int = Query(100_000, ge=10_000),
    max_drop: int = Query(10_000_000, ge=100_000),
    symbol: Optional[str] = Query(None),
):
    clean_symbol = _validate_symbol_input(symbol) if (symbol and str(symbol).strip()) else None
    items = list(OI_HISTORY)
    filtered = [
        a
        for a in items
        if min_drop <= a["oi_drop"] <= max_drop
        and (not clean_symbol or a["symbol"] == clean_symbol)
    ]
    return {
        "min_drop": min_drop,
        "max_drop": max_drop,
        "market_open": is_market_open(),
        "count": len(filtered),
        "alerts": filtered,
    }


def _is_ws_origin_allowed(websocket: WebSocket) -> bool:
    origin = (websocket.headers.get("origin") or "").strip().rstrip("/")
    if not origin:
        return True
    return origin in ALLOWED_ORIGINS


@app.websocket("/ws/oi-alerts")
async def ws_oi_alerts(websocket: WebSocket):
    if not _is_ws_origin_allowed(websocket):
        await websocket.close(code=1008)
        return
    if len(ALERT_CLIENTS) >= MAX_OI_ALERT_WS_CLIENTS:
        await websocket.close(code=1013)
        return
    await websocket.accept()
    ALERT_CLIENTS.add(websocket)
    try:
        await websocket.send_json(
            {
                "type": "OI_ALERT_SNAPSHOT",
                "market_open": is_market_open(),
                "alerts": list(OI_HISTORY)[:30] if is_market_open() else [],
            }
        )
        while True:
            msg = await websocket.receive_text()
            if len(msg.encode("utf-8")) > MAX_WS_MESSAGE_BYTES:
                await websocket.close(code=1009)
                break
    except WebSocketDisconnect:
        pass
    except Exception:
        pass
    finally:
        ALERT_CLIENTS.discard(websocket)


@app.websocket("/ws/option-chain")
async def ws_option_chain(
    websocket: WebSocket,
    symbol: str = Query("NIFTY"),
    expiry: Optional[str] = Query(None),
):
    if not _is_ws_origin_allowed(websocket):
        await websocket.close(code=1008)
        return
    if "token" in websocket.query_params:
        await websocket.close(code=1008)
        return
    if len(OPTION_CHAIN_CLIENTS) >= MAX_OPTION_CHAIN_WS_CLIENTS:
        await websocket.close(code=1013)
        return

    try:
        curr_symbol = _validate_symbol_input(symbol)
        curr_expiry = _validate_expiry_input(expiry)
    except HTTPException:
        await websocket.close(code=1008)
        return

    await websocket.accept()
    OPTION_CHAIN_CLIENTS.add(websocket)
    try:
        curr_token = (
            websocket.headers.get("x-upstox-session")
            or websocket.headers.get("X-Upstox-Session")
            or websocket.headers.get("x-upstox-token")
            or websocket.headers.get("X-Upstox-Token")
            or websocket.headers.get("authorization")
            or websocket.cookies.get(_SESSION_COOKIE_NAME)
            or ""
        ).strip()
        session_rejected = False

        def _apply_ws_frame(parsed: Any) -> bool:
            nonlocal curr_symbol, curr_expiry, curr_token, session_rejected
            if not isinstance(parsed, dict):
                return True
            if parsed.get("symbol"):
                curr_symbol = _validate_symbol_input(str(parsed["symbol"]))
            if "expiry" in parsed:
                curr_expiry = _validate_expiry_input(parsed["expiry"])
            for auth_field in ("session_id", "token"):
                val = parsed.get(auth_field)
                if isinstance(val, str) and val.strip():
                    curr_token = val.strip()
                    session_rejected = False
                    break
            return True

        # Wait briefly for initial AUTH_SUBSCRIBE frame so per-user session/token is captured before first fetch
        try:
            init_msg = await asyncio.wait_for(websocket.receive_text(), timeout=0.6)
            if init_msg:
                if len(init_msg.encode("utf-8")) > MAX_WS_MESSAGE_BYTES:
                    await websocket.close(code=1009)
                    return
                _apply_ws_frame(json.loads(init_msg))
        except asyncio.TimeoutError:
            pass
        except WebSocketDisconnect:
            return
        except HTTPException:
            await websocket.send_json(
                {"type": "OPTION_CHAIN_ERROR", "detail": "Invalid subscription parameters"}
            )
        except Exception:
            pass

        while True:
            effective_ws_tok = "" if session_rejected else resolve_effective_upstox_token(curr_token or None)
            ctx_reset = _UPSTOX_TOKEN_CTX.set(effective_ws_tok or None)
            try:
                if not effective_ws_tok:
                    chain_payload = await _build_free_option_chain_fallback(
                        symbol=curr_symbol, expiry=curr_expiry, auth_fallback=session_rejected
                    )
                else:
                    try:
                        chain_payload = await build_live_option_chain(
                            symbol=curr_symbol, expiry=curr_expiry
                        )
                    except Exception as exc:
                        if _is_auth_error(exc):
                            curr_token = ""
                            session_rejected = True
                            chain_payload = await _build_free_option_chain_fallback(
                                symbol=curr_symbol, expiry=curr_expiry, auth_fallback=True
                            )
                        else:
                            raise
                await websocket.send_json(
                    {"type": "OPTION_CHAIN_UPDATE", "data": chain_payload}
                )
            except HTTPException as exc:
                safe_msg = (
                    str(exc.detail)
                    if exc.status_code == 400
                    else "Unable to fetch option chain update"
                )
                await websocket.send_json(
                    {"type": "OPTION_CHAIN_ERROR", "detail": safe_msg}
                )
            except Exception:
                await websocket.send_json(
                    {"type": "OPTION_CHAIN_ERROR", "detail": "Unable to fetch option chain update"}
                )
            finally:
                _UPSTOX_TOKEN_CTX.reset(ctx_reset)

            try:
                msg = await asyncio.wait_for(websocket.receive_text(), timeout=5.0)
                if msg:
                    if len(msg.encode("utf-8")) > MAX_WS_MESSAGE_BYTES:
                        await websocket.close(code=1009)
                        break
                    _apply_ws_frame(json.loads(msg))
            except asyncio.TimeoutError:
                pass
            except HTTPException:
                await websocket.send_json(
                    {"type": "OPTION_CHAIN_ERROR", "detail": "Invalid subscription parameters"}
                )
            except json.JSONDecodeError:
                pass
    except WebSocketDisconnect:
        pass
    except Exception:
        pass
    finally:
        OPTION_CHAIN_CLIENTS.discard(websocket)


@app.get("/api/option-chain")
async def get_option_chain(
    symbol: str = Query("NIFTY"),
    expiry: Optional[str] = Query(None),
    x_upstox_token: Optional[str] = Header(default=None, alias="X-Upstox-Token"),
    x_upstox_session: Optional[str] = Header(default=None, alias="X-Upstox-Session"),
):
    clean_symbol = _validate_symbol_input(symbol)
    clean_expiry = _validate_expiry_input(expiry)
    oc_sem = _get_endpoint_semaphore("option_chain", 24)
    try:
        await asyncio.wait_for(oc_sem.acquire(), timeout=2.0)
    except asyncio.TimeoutError:
        raise HTTPException(
            status_code=429,
            detail="Option chain service is busy; please retry shortly",
            headers={"Retry-After": "2"},
        )

    effective_tok = resolve_effective_upstox_token(x_upstox_token or x_upstox_session)
    ctx_reset = _UPSTOX_TOKEN_CTX.set(effective_tok or None)
    try:
        if not effective_tok:
            return await _build_free_option_chain_fallback(
                symbol=clean_symbol, expiry=clean_expiry, auth_fallback=False
            )
        try:
            return await build_live_option_chain(symbol=clean_symbol, expiry=clean_expiry)
        except Exception as exc:
            if _is_auth_error(exc):
                print(f"[OPTION_CHAIN_AUTH_FALLBACK] symbol={clean_symbol} source=FREE_PREVIEW")
                return await _build_free_option_chain_fallback(
                    symbol=clean_symbol, expiry=clean_expiry, auth_fallback=True
                )
            raise
    finally:
        _UPSTOX_TOKEN_CTX.reset(ctx_reset)
        oc_sem.release()


def _is_invalid_key_error(exc: Exception) -> bool:
    hint = str(getattr(exc, "raw_hint", "") or "")
    txt = f"{hint} {repr(exc)}"
    return "UDAPI100011" in txt or "Invalid Instrument key" in txt


def _is_transient_net_err(exc: Exception) -> bool:
    txt = repr(exc)
    return (
        isinstance(exc, httpx.TimeoutException)
        or "ReadTimeout" in txt
        or "ConnectTimeout" in txt
        or "429" in txt
    )


_UPSTOX_5MIN_UNSUPPORTED = False
_UPSTOX_15MIN_UNSUPPORTED = False


def _is_invalid_interval_error(exc: Exception) -> bool:
    if isinstance(exc, HTTPException) and exc.status_code == 404:
        return True
    hint = str(getattr(exc, "raw_hint", "") or "").lower()
    txt = f"{hint} {repr(exc).lower()}"
    return (
        isinstance(exc, HTTPException)
        and exc.status_code == 400
        and ("interval" in txt or "udapi" in txt or "unit" in txt)
    ) or ("400" in txt and ("interval" in txt or "udapi" in txt))


def _is_rate_limit_error(exc: Exception) -> bool:
    if isinstance(exc, HTTPException) and exc.status_code == 429:
        return True
    hint = str(getattr(exc, "raw_hint", "") or "").lower()
    txt = f"{hint} {repr(exc).lower()}"
    return "429" in txt or "error 1015" in txt or "rate limit" in txt


def _is_auth_error(exc: Exception) -> bool:
    if isinstance(exc, HTTPException):
        if exc.status_code == 401:
            return True
        if exc.status_code == 403:
            hint_lower = str(getattr(exc, "raw_hint", "") or exc.detail or "").lower()
            if "1015" in hint_lower or "rate limit" in hint_lower:
                return False
            return True
    hint = str(getattr(exc, "raw_hint", "") or "").lower()
    txt = f"{hint} {repr(exc).lower()}"
    if "udapi100050" in txt or "invalid token" in txt or "unauthorized" in txt:
        return True
    return False


def _normalize_candle_interval(raw_iv: str) -> str:
    t = str(raw_iv or "1D").strip()
    if t == "1M":
        return "1M"
    tl = t.lower()
    if tl in ("1mo", "mo", "month", "monthly"):
        return "1M"
    if tl in ("1m", "1min", "1minute", "minute"):
        return "1m"
    if tl in ("3m", "3min", "3minute"):
        return "3m"
    if tl in ("5m", "5min", "5minute"):
        return "5m"
    if tl in ("15m", "15min", "15minute"):
        return "15m"
    if tl in ("30m", "30min", "30minute"):
        return "30m"
    if tl in ("1h", "60m", "60min", "60minute", "1hour"):
        return "1H"
    if tl in ("2h", "120m", "120min", "120minute", "2hour"):
        return "2H"
    if tl in ("4h", "240m", "240min", "240minute", "4hour"):
        return "4H"
    if tl in ("1w", "w", "week", "weekly"):
        return "1W"
    if tl in ("1d", "d", "day", "daily"):
        return "1D"
    return t or "1D"


_YFINANCE_INDEX_MAP: Dict[str, str] = {
    "NIFTY": "^NSEI",
    "NIFTY50": "^NSEI",
    "NIFTY 50": "^NSEI",
    "BANKNIFTY": "^NSEBANK",
    "NIFTYBANK": "^NSEBANK",
    "NIFTY BANK": "^NSEBANK",
    "FINNIFTY": "NIFTY_FIN_SERVICE.NS",
    "NIFTYFINSERVICE": "NIFTY_FIN_SERVICE.NS",
    "NIFTY FIN SERVICE": "NIFTY_FIN_SERVICE.NS",
    "MIDCPNIFTY": "NIFTY_MID_SELECT.NS",
    "NIFTYNXT50": "^NSMIDCP",
    "NIFTYNEXT50": "^NSMIDCP",
    "SENSEX": "^BSESN",
    "NIFTYIT": "^CNXIT",
    "INDIAVIX": "^INDIAVIX",
    "INDIA VIX": "^INDIAVIX",
    "NSE_INDEX|INDIA VIX": "^INDIAVIX",
}


def _to_yfinance_symbol(symbol: str) -> str:
    sym = str(symbol or "NIFTY").strip()
    sym_up = sym.upper()
    if sym_up in _YFINANCE_INDEX_MAP:
        return _YFINANCE_INDEX_MAP[sym_up]
    if sym_up.endswith(".NS") or sym_up.endswith(".BO") or sym.startswith("^"):
        return sym
    return f"{sym_up}.NS"


def _get_yfinance_semaphore() -> asyncio.Semaphore:
    loop = asyncio.get_running_loop()
    loop_id = id(loop)
    sem = _YFINANCE_SEMAPHORE_BY_LOOP.get(loop_id)
    if sem is None:
        sem = asyncio.Semaphore(SCANNER_CONCURRENCY)
        _YFINANCE_SEMAPHORE_BY_LOOP.clear()
        _YFINANCE_SEMAPHORE_BY_LOOP[loop_id] = sem
    return sem


def _fetch_yfinance_candles_sync(yf_symbol: str, norm_iv: str) -> List[Dict[str, Any]]:
    if yf is None:
        return []

    iv_lower = norm_iv.lower()
    yf_spec_map: Dict[str, Tuple[str, Tuple[str, ...], int, int, bool]] = {
        "1m": ("1m", ("7d", "5d", "1d"), 1, 1, False),
        "3m": ("1m", ("7d", "5d", "1d"), 1, 3, False),
        "5m": ("5m", ("60d", "30d", "15d"), 5, 5, False),
        "15m": ("15m", ("60d", "30d", "15d"), 15, 15, False),
        "30m": ("30m", ("60d", "30d", "15d"), 30, 30, False),
        "1h": ("60m", ("730d", "365d", "180d", "60d"), 60, 60, False),
        "2h": ("60m", ("730d", "365d", "180d", "60d"), 60, 120, False),
        "4h": ("60m", ("730d", "365d", "180d", "60d"), 60, 240, False),
        "1d": ("1d", ("15y", "10y", "5y", "2y"), 1440, 1440, True),
        "1w": ("1wk", ("15y", "10y", "5y", "2y"), 10080, 10080, True),
    }
    if norm_iv == "1M":
        yf_interval, yf_periods, src_mins, target_mins, is_daily = (
            "1mo",
            ("15y", "10y", "5y", "2y"),
            43200,
            43200,
            True,
        )
    else:
        yf_interval, yf_periods, src_mins, target_mins, is_daily = yf_spec_map.get(
            iv_lower, ("1d", ("15y", "10y", "5y", "2y"), 1440, 1440, True)
        )

    df = None
    for yf_period in yf_periods:
        try:
            ticker = yf.Ticker(yf_symbol)
            candidate_df = ticker.history(
                period=yf_period,
                interval=yf_interval,
                auto_adjust=False,
                actions=False,
                raise_errors=False,
            )
            if candidate_df is not None and not getattr(candidate_df, "empty", True):
                df = candidate_df
                break
        except Exception as exc:
            print(
                f"[YFINANCE_FETCH_ERR] ticker={yf_symbol} interval={norm_iv} period={yf_period} err={repr(exc)}"
            )
            continue

    if df is None or getattr(df, "empty", True):
        return []

    raw_rows: List[Tuple[datetime, float, float, float, float, int]] = []
    for idx_val, row in df.iterrows():
        try:
            dt = idx_val.to_pydatetime() if hasattr(idx_val, "to_pydatetime") else idx_val
            if not isinstance(dt, datetime):
                continue
            if dt.tzinfo is None:
                dt = dt.replace(tzinfo=IST)
            else:
                dt = dt.astimezone(IST)

            o = float(row.get("Open"))
            h = float(row.get("High"))
            l = float(row.get("Low"))
            c = float(row.get("Close"))
            if any(math.isnan(v) or math.isinf(v) for v in (o, h, l, c)):
                continue
            vol_raw = row.get("Volume", 0)
            v = 0 if (vol_raw is None or (isinstance(vol_raw, float) and math.isnan(vol_raw))) else int(vol_raw)
            raw_rows.append((dt, o, h, l, c, v))
        except Exception:
            continue

    if not raw_rows:
        return []

    raw_rows.sort(key=lambda item: item[0])

    if not is_daily and target_mins > src_mins:
        grouped: Dict[datetime, List[Tuple[datetime, float, float, float, float, int]]] = {}
        for item in raw_rows:
            dt = item[0]
            market_open = dt.replace(hour=9, minute=15, second=0, microsecond=0)
            mins_since_open = max(0, int((dt - market_open).total_seconds() // 60))
            bucket_idx = mins_since_open // target_mins
            bucket_dt = market_open + timedelta(minutes=bucket_idx * target_mins)
            grouped.setdefault(bucket_dt, []).append(item)

        resampled: List[Tuple[datetime, float, float, float, float, int]] = []
        for b_dt in sorted(grouped.keys()):
            items = grouped[b_dt]
            resampled.append(
                (
                    b_dt,
                    items[0][1],
                    max(x[2] for x in items),
                    min(x[3] for x in items),
                    items[-1][4],
                    sum(x[5] for x in items),
                )
            )
        raw_rows = resampled

    candles: List[Dict[str, Any]] = []
    seen_times: Set[Any] = set()
    for dt, o, h, l, c, v in raw_rows:
        time_val: Any = dt.strftime("%Y-%m-%d") if is_daily else int(dt.timestamp())
        if time_val in seen_times:
            continue
        seen_times.add(time_val)
        candles.append(
            {
                "time": time_val,
                "open": round(o, 2),
                "high": round(h, 2),
                "low": round(l, 2),
                "close": round(c, 2),
                "volume": v,
                "oi": 0,
            }
        )

    return candles


async def _fetch_yfinance_candles(
    meta: Dict[str, Any], raw_interval: str
) -> List[Dict[str, Any]]:
    norm_iv = _normalize_candle_interval(raw_interval)
    sym = str(meta.get("symbol") or "NIFTY").strip().upper()
    yf_sym = _to_yfinance_symbol(sym)
    cache_key = f"FREE:{sym}:{norm_iv}"
    ttl_sec = _get_candle_cache_ttl(norm_iv)

    cached_entry = FREE_CANDLE_CACHE.get(cache_key)
    if cached_entry and (time.monotonic() - cached_entry[0]) < ttl_sec and cached_entry[1]:
        return [dict(bar) for bar in cached_entry[1]]

    inflight = _FREE_CANDLE_INFLIGHT.get(cache_key)
    if inflight is not None and not inflight.done():
        shared = await asyncio.shield(inflight)
        return [dict(bar) for bar in shared]

    loop = asyncio.get_running_loop()
    inflight_fut: asyncio.Future = loop.create_future()
    inflight_fut.add_done_callback(_consume_future_exception)
    _FREE_CANDLE_INFLIGHT[cache_key] = inflight_fut
    try:
        _sym_raw = str((meta or {}).get("symbol") or "NIFTY").strip().upper()
        yf_symbol = _to_yfinance_symbol(_sym_raw)
        candles = await _fetch_direct_yahoo_candles(yf_symbol, norm_iv)
        if not candles:
            yf_sem = _get_yfinance_semaphore()
            async with yf_sem:
                candles = await asyncio.to_thread(_fetch_yfinance_candles_sync, yf_symbol, norm_iv)
        if norm_iv == "1D":
            try:
                eod_bar = await _fetch_bhavcopy_eod_bar(meta)
                if eod_bar and float(eod_bar.get("close") or 0) > 0:
                    clean_eod = {
                        "time": str(eod_bar["time"])[:10],
                        "open": float(eod_bar["open"]),
                        "high": float(eod_bar["high"]),
                        "low": float(eod_bar["low"]),
                        "close": float(eod_bar["close"]),
                        "volume": int(eod_bar.get("volume") or 0),
                        "oi": 0,
                    }
                    if not candles:
                        candles = [clean_eod]
                    elif str(candles[-1]["time"])[:10] == clean_eod["time"]:
                        candles[-1] = clean_eod
                    elif str(candles[-1]["time"])[:10] < clean_eod["time"]:
                        candles.append(clean_eod)
            except Exception:
                pass

        if candles:
            disk_free_key = f"FREE:{sym}:{norm_iv}"
            prev_disk_bars, _ = await asyncio.to_thread(_disk_cache_load_candles, disk_free_key)
            if prev_disk_bars:
                candles = _merge_candle_bars(prev_disk_bars, candles)
            is_yf_intraday_capped = norm_iv in ("5m", "15m", "30m", "1H", "2H", "4H")
            await asyncio.to_thread(
                _disk_cache_save_candles,
                disk_free_key,
                candles,
                source="YAHOO_NSE_DELAYED",
                history_capped=is_yf_intraday_capped,
            )
            now_ts = time.monotonic()
            copied = [dict(bar) for bar in candles]
            _set_bounded_cache(
                FREE_CANDLE_CACHE,
                cache_key,
                now_ts,
                copied,
                ttl_default=900.0,
                max_entries=MAX_FREE_CANDLE_CACHE_ENTRIES,
            )
            _set_bounded_cache(
                FREE_SCANNER_CACHE,
                (sym, norm_iv),
                now_ts,
                [dict(bar) for bar in copied],
                ttl_default=SCANNER_CACHE_TTL_SEC,
                max_entries=MAX_FREE_SCANNER_CACHE_ENTRIES,
            )
        else:
            disk_free_bars, _ = await asyncio.to_thread(_disk_cache_load_candles, f"FREE:{sym}:{norm_iv}")
            if disk_free_bars:
                candles = disk_free_bars
        if not inflight_fut.done():
            inflight_fut.set_result(candles)
        return candles
    except Exception as exc:
        if not inflight_fut.done():
            inflight_fut.set_exception(exc)
        raise
    finally:
        if _FREE_CANDLE_INFLIGHT.get(cache_key) is inflight_fut:
            _FREE_CANDLE_INFLIGHT.pop(cache_key, None)


async def _fetch_candles_for_target(
    meta: Dict[str, Any],
    inst_label: str,
    target_key: str,
    raw_interval: str,
    before_ts: Optional[int] = None,
    from_date: Optional[str] = None,
    to_date_param: Optional[str] = None,
) -> List[Dict[str, Any]]:
    global _UPSTOX_5MIN_UNSUPPORTED, _UPSTOX_15MIN_UNSUPPORTED
    clean_key = str(target_key or "").strip()
    if not clean_key or "|" not in clean_key:
        print(
            f"[CANDLES_INVALID_KEY] symbol={meta.get('symbol')} instrument={inst_label} key={clean_key!r}"
        )
        return []

    encoded_key = quote(unquote(clean_key), safe="")
    norm_iv = _normalize_candle_interval(raw_interval)
    iv_lower = norm_iv.lower()
    tok_scope = _token_fingerprint(resolve_effective_upstox_token())
    range_suffix = f":{before_ts or ''}:{from_date or ''}:{to_date_param or ''}"
    cache_key = f"{tok_scope}:{clean_key}:{norm_iv}{range_suffix}"
    disk_key = f"UPSTOX:{clean_key}:{norm_iv}"
    ttl_sec = _get_candle_cache_ttl(norm_iv)

    cached_entry = CANDLE_CACHE.get(cache_key)
    if cached_entry and (time.monotonic() - cached_entry[0]) < ttl_sec and cached_entry[1]:
        return [dict(bar) for bar in cached_entry[1]]

    inflight = _CANDLE_INFLIGHT.get(cache_key)
    if inflight is not None and not inflight.done():
        shared = await asyncio.shield(inflight)
        return [dict(bar) for bar in shared]

    loop = asyncio.get_running_loop()
    inflight_fut: asyncio.Future = loop.create_future()
    inflight_fut.add_done_callback(_consume_future_exception)
    _CANDLE_INFLIGHT[cache_key] = inflight_fut
    try:
        disk_bars, disk_meta = await asyncio.to_thread(_disk_cache_load_candles, disk_key)
        is_paginated_request = bool(before_ts is not None or from_date or to_date_param)
        disk_fresh = bool(
            disk_bars
            and disk_meta.get("updated_at")
            and (time.time() - float(disk_meta["updated_at"])) < ttl_sec
        )

        # Serve directly from persistent SQLite cache if fresh and covers requested window
        if disk_fresh and not is_paginated_request:
            candles = disk_bars
        elif disk_bars and before_ts is not None:
            older_on_disk = [
                b for b in disk_bars if _candle_time_to_sort_ts(b.get("time")) < before_ts
            ]
            if len(older_on_disk) >= 120 or bool(disk_meta.get("history_capped")):
                candles = disk_bars
            else:
                end_dt = datetime.fromtimestamp(before_ts - 60, tz=IST).date()
                fetched = await _fetch_candles_for_target_uncached(
                    meta,
                    inst_label,
                    clean_key,
                    encoded_key,
                    norm_iv,
                    iv_lower,
                    end_date_override=end_dt,
                    existing_bars=disk_bars,
                )
                candles = _merge_candle_bars(disk_bars, fetched)
                await asyncio.to_thread(
                    _disk_cache_save_candles,
                    disk_key,
                    candles,
                    source="UPSTOX_LIVE",
                    history_capped=len(fetched) == 0,
                )
        else:
            end_override = (
                datetime.strptime(to_date_param, "%Y-%m-%d").date()
                if to_date_param
                else None
            )
            start_override = (
                datetime.strptime(from_date, "%Y-%m-%d").date()
                if from_date
                else None
            )
            fetched = await _fetch_candles_for_target_uncached(
                meta,
                inst_label,
                clean_key,
                encoded_key,
                norm_iv,
                iv_lower,
                start_date_override=start_override,
                end_date_override=end_override,
                existing_bars=disk_bars,
            )
            candles = _merge_candle_bars(disk_bars, fetched) if disk_bars else fetched
            if candles:
                await asyncio.to_thread(
                    _disk_cache_save_candles,
                    disk_key,
                    candles,
                    source="UPSTOX_LIVE",
                    history_capped=False,
                )

        if candles:
            _set_bounded_cache(
                CANDLE_CACHE,
                cache_key,
                time.monotonic(),
                [dict(bar) for bar in candles],
                ttl_default=900.0,
                max_entries=MAX_CANDLE_CACHE_ENTRIES,
            )
        if not inflight_fut.done():
            inflight_fut.set_result(candles)
        return candles
    except Exception as exc:
        if not inflight_fut.done():
            inflight_fut.set_exception(exc)
        raise
    finally:
        if _CANDLE_INFLIGHT.get(cache_key) is inflight_fut:
            _CANDLE_INFLIGHT.pop(cache_key, None)


async def _fetch_candles_for_target_uncached(
    meta: Dict[str, Any],
    inst_label: str,
    clean_key: str,
    encoded_key: str,
    norm_iv: str,
    iv_lower: str,
    start_date_override: Optional[Any] = None,
    end_date_override: Optional[Any] = None,
    existing_bars: Optional[List[Dict[str, Any]]] = None,
) -> List[Dict[str, Any]]:
    global _UPSTOX_5MIN_UNSUPPORTED, _UPSTOX_15MIN_UNSUPPORTED

    bucket_map = {
        "1m": 1,
        "3m": 3,
        "5m": 5,
        "15m": 15,
        "30m": 30,
        "1h": 60,
        "2h": 120,
        "4h": 240,
    }
    target_bucket_mins = 1 if norm_iv == "1M" else bucket_map.get(iv_lower, 1)
    is_weekly = norm_iv == "1W"
    is_monthly = norm_iv == "1M"
    is_daily = norm_iv == "1D" or is_weekly or is_monthly

    # Candidate tuples: (api_ver, hist_spec, source_mins, max_chunk_days, intra_spec)
    # V3 is tried first (supports native 1m/5m/15m/30m/1H/1D), with V2 + 1m resampling fallbacks.
    if is_daily:
        iv_candidates = [
            ("v3", "days/1", 1440, 1095, "minutes/1"),
            ("v2", "day", 1440, 365, "1minute"),
        ]
    elif target_bucket_mins == 5:
        iv_candidates = [("v3", "minutes/5", 5, 25, "minutes/5")]
        if not _UPSTOX_5MIN_UNSUPPORTED:
            iv_candidates.append(("v2", "5minute", 5, 20, "5minute"))
        iv_candidates.extend(
            [
                ("v3", "minutes/1", 1, 15, "minutes/1"),
                ("v2", "1minute", 1, 15, "1minute"),
            ]
        )
    elif target_bucket_mins == 15:
        iv_candidates = [("v3", "minutes/15", 15, 25, "minutes/15")]
        if not _UPSTOX_15MIN_UNSUPPORTED:
            iv_candidates.append(("v2", "15minute", 15, 20, "15minute"))
        iv_candidates.extend(
            [
                ("v3", "minutes/1", 1, 15, "minutes/1"),
                ("v2", "1minute", 1, 15, "1minute"),
            ]
        )
    elif target_bucket_mins == 30:
        iv_candidates = [
            ("v3", "minutes/30", 30, 60, "minutes/30"),
            ("v2", "30minute", 30, 30, "30minute"),
            ("v3", "minutes/1", 1, 15, "minutes/1"),
            ("v2", "1minute", 1, 15, "1minute"),
        ]
    elif target_bucket_mins >= 60 and target_bucket_mins % 60 == 0:
        hrs = max(1, min(5, target_bucket_mins // 60))
        iv_candidates = [
            ("v3", f"hours/{hrs}", hrs * 60, 60, f"hours/{hrs}"),
            ("v3", "minutes/30", 30, 60, "minutes/30"),
            ("v2", "30minute", 30, 30, "30minute"),
            ("v3", "minutes/1", 1, 15, "minutes/1"),
            ("v2", "1minute", 1, 15, "1minute"),
        ]
    elif target_bucket_mins == 3:
        iv_candidates = [
            ("v3", "minutes/3", 3, 25, "minutes/3"),
            ("v3", "minutes/1", 1, 15, "minutes/1"),
            ("v2", "1minute", 1, 15, "1minute"),
        ]
    else:
        iv_candidates = [
            ("v3", "minutes/1", 1, 15, "minutes/1"),
            ("v2", "1minute", 1, 15, "1minute"),
        ]

    today = datetime.now(IST).date()
    effective_end_date = end_date_override if end_date_override is not None else today
    to_date = effective_end_date.strftime("%Y-%m-%d")

    if is_monthly or is_weekly or is_daily:
        lookback_days = _HIGHER_TF_TARGET_LOOKBACK_DAYS  # 15 years (5475 days)
    elif target_bucket_mins >= 5:
        lookback_days = _INTRADAY_TARGET_LOOKBACK_DAYS   # 5 years (1825 days)
    elif target_bucket_mins >= 3:
        lookback_days = 30
    else:
        lookback_days = 10

    # Incremental catch-up when SQLite cache already holds history up to a recent date
    if existing_bars and start_date_override is None and end_date_override is None:
        newest_bar_ts = _candle_time_to_sort_ts(existing_bars[-1].get("time"))
        if newest_bar_ts > 0:
            newest_bar_date = datetime.fromtimestamp(newest_bar_ts, tz=IST).date()
            gap_days = (today - newest_bar_date).days + 2
            if 0 < gap_days < lookback_days:
                lookback_days = max(gap_days, 5)

    client = await get_http_client()
    chunk_sem = asyncio.Semaphore(SCANNER_CONCURRENCY)

    async def _fetch_chunk_path(path: str) -> Any:
        async with chunk_sem:
            return await fetch_upstox_get(client, path)

    def _build_hist_path(
        api_ver: str, iv_spec: str, c_to_str: str, c_from_str: str
    ) -> str:
        prefix = "/v3" if api_ver == "v3" else "/v2"
        return f"{prefix}/historical-candle/{encoded_key}/{iv_spec}/{c_to_str}/{c_from_str}"

    def _build_intra_path(api_ver: str, intra_spec: str) -> str:
        prefix = "/v3" if api_ver == "v3" else "/v2"
        return f"{prefix}/historical-candle/intraday/{encoded_key}/{intra_spec}"

    async def _fetch_hist_chunked(
        api_ver: str, iv_spec: str, chunk_days: int, range_start: Any
    ) -> Tuple[List[List[Any]], bool, bool]:
        chunk_paths: List[str] = []
        cursor_to = effective_end_date
        while cursor_to >= range_start and len(chunk_paths) < _MAX_HIST_CHUNKS_PER_REQ:
            cursor_from = max(range_start, cursor_to - timedelta(days=chunk_days - 1))
            c_to_str = cursor_to.strftime("%Y-%m-%d")
            c_from_str = cursor_from.strftime("%Y-%m-%d")
            chunk_paths.append(_build_hist_path(api_ver, iv_spec, c_to_str, c_from_str))
            if cursor_from <= range_start:
                break
            cursor_to = cursor_from - timedelta(days=1)

        chunk_results = await asyncio.gather(
            *[_fetch_chunk_path(p) for p in chunk_paths],
            return_exceptions=True,
        )
        merged: List[List[Any]] = []
        saw_invalid_key = False
        saw_unsupported_iv = False
        for idx, res in enumerate(chunk_results):
            if isinstance(res, Exception):
                if _is_auth_error(res):
                    raise res
                if _is_invalid_key_error(res):
                    saw_invalid_key = True
                elif _is_invalid_interval_error(res):
                    saw_unsupported_iv = True
                else:
                    print(
                        f"[HIST_CHUNK_ERR] path={chunk_paths[idx]} err={repr(res)}"
                    )
            else:
                merged.extend(res.get("data", {}).get("candles", []) or [])
        return merged, saw_invalid_key, saw_unsupported_iv

    def _mark_unsupported_iv(api_ver: str, iv_spec: str) -> None:
        global _UPSTOX_5MIN_UNSUPPORTED, _UPSTOX_15MIN_UNSUPPORTED
        if api_ver == "v2":
            if iv_spec == "5minute":
                _UPSTOX_5MIN_UNSUPPORTED = True
            elif iv_spec == "15minute":
                _UPSTOX_15MIN_UNSUPPORTED = True

    async def _fetch_for_iv(
        api_ver: str,
        iv_spec: str,
        chunk_size: int,
        intra_spec: str,
        eff_lookback_days: int,
    ) -> Tuple[List[List[Any]], List[List[Any]], bool, bool]:
        eff_start = (
            start_date_override
            if start_date_override is not None
            else effective_end_date - timedelta(days=max(1, eff_lookback_days - 1))
        )
        eff_from = eff_start.strftime("%Y-%m-%d")
        fetch_intra = end_date_override is None or end_date_override >= today
        intra_path = _build_intra_path(api_ver, intra_spec)

        hist_out: List[List[Any]] = []
        invalid_key = False
        unsupported_iv = False
        hist_failed = False
        saw_rate_limit = False

        if eff_lookback_days > chunk_size or (effective_end_date - eff_start).days + 1 > chunk_size:
            tasks = [_fetch_hist_chunked(api_ver, iv_spec, chunk_size, eff_start)]
            if fetch_intra:
                tasks.append(fetch_upstox_get(client, intra_path))
            results = await asyncio.gather(*tasks, return_exceptions=True)
            hist_chunk_res = results[0]
            intra_res = results[1] if fetch_intra else {"data": {"candles": []}}
            if isinstance(hist_chunk_res, Exception):
                if _is_auth_error(hist_chunk_res):
                    raise hist_chunk_res
                hist_failed = True
                if _is_rate_limit_error(hist_chunk_res):
                    saw_rate_limit = True
                elif _is_invalid_key_error(hist_chunk_res):
                    invalid_key = True
                elif _is_invalid_interval_error(hist_chunk_res):
                    unsupported_iv = True
                    _mark_unsupported_iv(api_ver, iv_spec)
                else:
                    print(f"[HIST_CHUNKED_ERR] spec={api_ver}:{iv_spec} err={repr(hist_chunk_res)}")
            else:
                hist_out, invalid_key, unsupported_iv = hist_chunk_res
                if unsupported_iv:
                    _mark_unsupported_iv(api_ver, iv_spec)
        else:
            hist_path = _build_hist_path(api_ver, iv_spec, to_date, eff_from)
            tasks = [fetch_upstox_get(client, hist_path)]
            if fetch_intra:
                tasks.append(fetch_upstox_get(client, intra_path))
            results = await asyncio.gather(*tasks, return_exceptions=True)
            hist_res = results[0]
            intra_res = results[1] if fetch_intra else {"data": {"candles": []}}
            if isinstance(hist_res, Exception):
                if _is_auth_error(hist_res):
                    raise hist_res
                hist_failed = True
                if _is_rate_limit_error(hist_res):
                    saw_rate_limit = True
                elif _is_invalid_key_error(hist_res):
                    invalid_key = True
                elif _is_invalid_interval_error(hist_res):
                    unsupported_iv = True
                    _mark_unsupported_iv(api_ver, iv_spec)
                else:
                    print(f"[HIST_ERR] path={hist_path} err={repr(hist_res)}")
            else:
                hist_out = hist_res.get("data", {}).get("candles", []) or []

        intra_out: List[List[Any]] = []
        if isinstance(intra_res, Exception):
            if _is_auth_error(intra_res):
                raise intra_res
            if _is_rate_limit_error(intra_res):
                saw_rate_limit = True
            elif _is_invalid_key_error(intra_res):
                invalid_key = True
            elif _is_invalid_interval_error(intra_res):
                unsupported_iv = True
                _mark_unsupported_iv(api_ver, iv_spec)
            else:
                print(f"[INTRA_ERR] path={intra_path} err={repr(intra_res)}")
        else:
            intra_out = intra_res.get("data", {}).get("candles", []) or []

        # Retry with to_date=yesterday only if primary historical succeeded with empty candles
        if (
            not hist_out
            and not hist_failed
            and not saw_rate_limit
            and not invalid_key
            and not unsupported_iv
            and end_date_override is None
        ):
            yest_date = today - timedelta(days=1)
            short_days = min(eff_lookback_days, 30 if is_daily else 15)
            short_from = (yest_date - timedelta(days=max(3, short_days - 1))).strftime("%Y-%m-%d")
            yest_to = yest_date.strftime("%Y-%m-%d")
            short_path = _build_hist_path(api_ver, iv_spec, yest_to, short_from)
            try:
                short_res = await fetch_upstox_get(client, short_path)
                short_candles = short_res.get("data", {}).get("candles", []) or []
                if short_candles:
                    hist_out = short_candles
            except Exception as exc:
                if _is_auth_error(exc):
                    raise exc
                if _is_rate_limit_error(exc):
                    saw_rate_limit = True
                elif _is_invalid_key_error(exc):
                    invalid_key = True
                elif _is_invalid_interval_error(exc):
                    unsupported_iv = True
                    _mark_unsupported_iv(api_ver, iv_spec)
                else:
                    print(f"[HIST_YEST_RETRY_ERR] path={short_path} err={repr(exc)}")

        return hist_out, intra_out, invalid_key, saw_rate_limit

    raw_hist_candles: List[List[Any]] = []
    raw_intra_candles: List[List[Any]] = []
    backup_intra_candles: List[List[Any]] = []
    chosen_source_mins = target_bucket_mins
    hit_rate_limit = False
    for api_ver, iv_spec, src_mins, chunk_days, intra_spec in iv_candidates:
        # Full lookback depth for resampling fallbacks (bounded safely by _MAX_HIST_CHUNKS_PER_REQ)
        eff_days = lookback_days
        h_part, i_part, is_bad_key, saw_rl = await _fetch_for_iv(
            api_ver, iv_spec, chunk_days, intra_spec, eff_days
        )
        if saw_rl:
            hit_rate_limit = True
        if h_part:
            raw_hist_candles = h_part
            raw_intra_candles = i_part
            chosen_source_mins = src_mins
            break
        if i_part and not backup_intra_candles:
            backup_intra_candles = i_part
            chosen_source_mins = src_mins
        if is_bad_key or saw_rl:
            break

    if not raw_hist_candles and not raw_intra_candles and backup_intra_candles:
        raw_intra_candles = backup_intra_candles

    if not raw_hist_candles and not raw_intra_candles and hit_rate_limit:
        raise HTTPException(
            status_code=429,
            detail=f"Upstox rate limit (429/1015) fetching {meta.get('symbol')} {norm_iv}",
        )

    raw_candles: List[List[Any]] = list(raw_hist_candles)
    if is_daily and raw_intra_candles:
        today_str = today.strftime("%Y-%m-%d")
        has_today = any(str(c[0]).startswith(today_str) for c in raw_candles)
        if not has_today:
            ordered = list(reversed(raw_intra_candles))
            o = float(ordered[0][1])
            h = max(float(x[2]) for x in ordered)
            l = min(float(x[3]) for x in ordered)
            cl = float(ordered[-1][4])
            v = sum(int(x[5] or 0) for x in ordered)
            raw_candles.insert(
                0, [f"{today_str}T00:00:00+05:30", o, h, l, cl, v, 0]
            )
    elif not is_daily and raw_intra_candles:
        raw_candles = raw_intra_candles + raw_candles

    by_ts: Dict[str, List[Any]] = {}
    for c in raw_candles:
        if isinstance(c, (list, tuple)) and len(c) >= 5:
            by_ts[str(c[0])] = list(c)

    sorted_raw = [by_ts[k] for k in sorted(by_ts.keys())]

    if not is_daily and target_bucket_mins > chosen_source_mins and sorted_raw:
        grouped: Dict[datetime, List[List[Any]]] = {}
        for c in sorted_raw:
            ts_str = str(c[0])
            dt = datetime.fromisoformat(ts_str)
            if dt.tzinfo is None:
                dt = dt.replace(tzinfo=IST)
            else:
                dt = dt.astimezone(IST)

            if target_bucket_mins == 5:
                ts_epoch = int(dt.timestamp())
                bucket_ts = ts_epoch - (ts_epoch % 300)
                bucket_dt = datetime.fromtimestamp(bucket_ts, tz=IST)
            else:
                market_open = dt.replace(hour=9, minute=15, second=0, microsecond=0)
                mins_since_open = max(
                    0, int((dt - market_open).total_seconds() // 60)
                )
                bucket_idx = mins_since_open // target_bucket_mins
                bucket_dt = market_open + timedelta(minutes=bucket_idx * target_bucket_mins)
            grouped.setdefault(bucket_dt, []).append(c)

        aggregated_raw: List[List[Any]] = []
        for b_dt in sorted(grouped.keys()):
            items = grouped[b_dt]
            o = float(items[0][1])
            h = max(float(x[2]) for x in items)
            l = min(float(x[3]) for x in items)
            cl = float(items[-1][4])
            v = sum(int(x[5] or 0) for x in items)
            oi = int(items[-1][6] or 0) if len(items[-1]) > 6 else 0
            aggregated_raw.append([b_dt.isoformat(), o, h, l, cl, v, oi])
        sorted_raw = aggregated_raw

    if (is_weekly or is_monthly) and sorted_raw:
        p_grouped: Dict[str, List[List[Any]]] = {}
        for c in sorted_raw:
            dt = datetime.fromisoformat(str(c[0]))
            if is_monthly:
                p_key = dt.strftime("%Y-%m-01")
            else:
                monday = dt.date() - timedelta(days=dt.weekday())
                p_key = monday.strftime("%Y-%m-%d")
            p_grouped.setdefault(p_key, []).append(c)

        p_raw: List[List[Any]] = []
        for pk in sorted(p_grouped.keys()):
            items = p_grouped[pk]
            p_raw.append(
                [
                    f"{pk}T00:00:00+05:30",
                    float(items[0][1]),
                    max(float(x[2]) for x in items),
                    min(float(x[3]) for x in items),
                    float(items[-1][4]),
                    sum(int(x[5] or 0) for x in items),
                    int(items[-1][6] or 0) if len(items[-1]) > 6 else 0,
                ]
            )
        sorted_raw = p_raw

    candles: List[Dict[str, Any]] = []
    seen_times = set()
    for c in sorted_raw:
        ts_str = str(c[0])
        try:
            dt = datetime.fromisoformat(ts_str)
            time_val: Any = ts_str[:10] if is_daily else int(dt.timestamp())
        except Exception:
            time_val = ts_str[:10] if is_daily else ts_str

        if time_val in seen_times:
            continue
        seen_times.add(time_val)

        candles.append(
            {
                "time": time_val,
                "open": float(c[1]),
                "high": float(c[2]),
                "low": float(c[3]),
                "close": float(c[4]),
                "volume": int(c[5] or 0),
                "oi": int(c[6] or 0) if len(c) > 6 else 0,
            }
        )

    if not candles:
        print(
            f"[CANDLES_RESULT_EMPTY] symbol={meta.get('symbol')} instrument={inst_label} key={clean_key} interval={norm_iv}"
        )

    return candles


def _extract_strike_from_suffix(rem: str) -> Optional[float]:
    clean = str(rem or "").strip(" -_")
    if not clean:
        return None
    m_month_compact = re.match(
        r"^\d{2,4}(?:JAN|FEB|MAR|APR|MAY|JUN|JUL|AUG|SEP|OCT|NOV|DEC)[\s_-]*(\d+(?:\.\d+)?)$",
        clean,
    )
    if m_month_compact:
        try:
            return float(m_month_compact.group(1))
        except Exception:
            return None
    m_month_spaced = re.match(
        r"^\d{1,2}[\s_-]+(?:JAN|FEB|MAR|APR|MAY|JUN|JUL|AUG|SEP|OCT|NOV|DEC)(?:[\s_-]+\d{2,4})?[\s_-]+(\d+(?:\.\d+)?)$",
        clean,
    )
    if m_month_spaced:
        try:
            return float(m_month_spaced.group(1))
        except Exception:
            return None
    m_weekly = re.match(r"^\d{2}[OND1-9]\d{2}(\d+(?:\.\d+)?)$", clean)
    if m_weekly:
        try:
            return float(m_weekly.group(1))
        except Exception:
            return None
    m_plain = re.match(r"^(\d+(?:\.\d+)?)$", clean)
    if m_plain:
        try:
            return float(m_plain.group(1))
        except Exception:
            return None
    tokens = re.split(r"[\s_-]+", clean)
    for tok in reversed(tokens):
        if re.match(r"^\d+(?:\.\d+)?$", tok):
            try:
                return float(tok)
            except Exception:
                pass
    return None


def _parse_option_symbol(
    raw_symbol: str,
) -> Optional[Tuple[str, Optional[float], str]]:
    sym = str(raw_symbol or "").strip().upper()
    if not sym or sym in SYMBOL_MAP or sym in SPECIAL_INDEX_MAP or "|" in sym:
        return None
    if not (sym.endswith("CE") or sym.endswith("PE")):
        return None

    opt_side = sym[-2:]
    stem = sym[:-2].strip(" -_")
    if not stem:
        return None

    known_underlyings = sorted(SYMBOL_MAP.keys(), key=len, reverse=True)
    for base in known_underlyings:
        if stem == base:
            return base, None, opt_side
        if stem.startswith(base):
            rest = stem[len(base) :]
            if rest and (rest[0] in (" ", "-", "_") or rest[0].isdigit()):
                return base, _extract_strike_from_suffix(rest), opt_side

    if not _OPTION_CONTRACT_RE.search(sym) and sym not in FO_SYMBOL_KEY_MAP:
        return None

    if " " in stem or "-" in stem or "_" in stem:
        parts = [p for p in re.split(r"[\s_-]+", stem) if p]
        if parts:
            underlying = parts[0]
            rest = " ".join(parts[1:])
            return underlying, _extract_strike_from_suffix(rest), opt_side

    m_generic = re.match(
        r"^([A-Z0-9&-]+?)(?:\d{2,4}(?:JAN|FEB|MAR|APR|MAY|JUN|JUL|AUG|SEP|OCT|NOV|DEC)|\d{2}[OND1-9]\d{2})?(\d+(?:\.\d+)?)$",
        stem,
    )
    if m_generic:
        underlying = m_generic.group(1)
        try:
            strike_val = float(m_generic.group(2))
        except Exception:
            strike_val = None
        return underlying, strike_val, opt_side

    return None


@app.get("/api/candles")
@app.get("/candles")
async def get_live_candles(
    symbol: str = Query("NIFTY"),
    instrument: str = Query("SPOT"),
    interval: str = Query("1D"),
    expiry: Optional[str] = Query(None),
    strike: Optional[float] = Query(None),
    instrument_key: Optional[str] = Query(None),
    before: Optional[str] = Query(None),
    from_date: Optional[str] = Query(None),
    to_date: Optional[str] = Query(None),
    limit: Optional[int] = Query(None, ge=1, le=10000),
    x_upstox_token: Optional[str] = Header(default=None, alias="X-Upstox-Token"),
    x_upstox_session: Optional[str] = Header(default=None, alias="X-Upstox-Session"),
):
    raw_symbol = _validate_symbol_input(symbol)
    inst_upper = _validate_instrument_input(instrument)
    raw_iv = _validate_interval_input(interval)
    clean_expiry = _validate_expiry_input(expiry)
    resolved_strike = _validate_strike_input(strike)
    explicit_key = _validate_instrument_key_input(instrument_key)
    clean_before, before_ts = _validate_before_input(before)
    clean_from_date = _validate_optional_iso_date(from_date, "from_date")
    clean_to_date = _validate_optional_iso_date(to_date, "to_date")
    if clean_from_date and clean_to_date and clean_from_date > clean_to_date:
        raise HTTPException(status_code=400, detail="from_date must be <= to_date")

    candles_sem = _get_endpoint_semaphore("candles", 30)
    try:
        await asyncio.wait_for(candles_sem.acquire(), timeout=2.0)
    except asyncio.TimeoutError:
        raise HTTPException(
            status_code=429,
            detail="Candles service is busy; please retry shortly",
            headers={"Retry-After": "2"},
        )

    effective_tok = resolve_effective_upstox_token(x_upstox_token or x_upstox_session)
    ctx_reset = _UPSTOX_TOKEN_CTX.set(effective_tok or None)
    try:
        effective_symbol = raw_symbol
        expiry = clean_expiry

        if not explicit_key and "|" in str(symbol or ""):
            explicit_key = _validate_instrument_key_input(symbol)
            if inst_upper == "SPOT" and explicit_key.upper().startswith("NSE_FO|"):
                inst_upper = "OPT"

        direct_fo_key = FO_SYMBOL_KEY_MAP.get(raw_symbol) or FO_SYMBOL_KEY_MAP.get(
            re.sub(r"\s+", "", raw_symbol)
        )
        parsed_opt = _parse_option_symbol(raw_symbol)
        if parsed_opt is not None:
            opt_underlying, opt_strike, opt_side = parsed_opt
            effective_symbol = opt_underlying
            if inst_upper not in ("CE", "PE", "OPT", "OPTION"):
                inst_upper = opt_side
            if resolved_strike is None and opt_strike is not None:
                resolved_strike = opt_strike
        elif direct_fo_key and inst_upper not in ("CE", "PE", "OPT", "OPTION"):
            direct_fo_upper = str(direct_fo_key).strip().upper()
            if raw_symbol.endswith("CE") or direct_fo_upper.endswith("CE"):
                inst_upper = "CE"
            elif raw_symbol.endswith("PE") or direct_fo_upper.endswith("PE"):
                inst_upper = "PE"
            else:
                inst_upper = "OPT"

        meta = resolve_symbol(effective_symbol)
        norm_iv = _normalize_candle_interval(raw_iv)
        target_lookback_days = _target_lookback_days_for_interval(norm_iv)
        is_daily_iv = norm_iv in ("1D", "1W", "1M")
        pagination_key = f"{clean_before or ''}:{clean_from_date or ''}:{clean_to_date or ''}:{limit or ''}"
        feed_scope = f"LIVE:{_token_fingerprint(effective_tok)}" if effective_tok else "FREE"
        api_cache_key = (
            f"{feed_scope}:{meta['symbol']}:{inst_upper}:{norm_iv}:"
            f"{resolved_strike if resolved_strike is not None else ''}:"
            f"{expiry or ''}:{explicit_key}:{pagination_key}"
        )
        api_ttl = _get_candle_cache_ttl(norm_iv)
        cached_api_entry = CANDLE_API_RESPONSE_CACHE.get(api_cache_key)
        if (
            cached_api_entry
            and (time.monotonic() - cached_api_entry[0]) < api_ttl
            and cached_api_entry[1].get("candles")
        ):
            cached_payload = dict(cached_api_entry[1])
            cached_payload["candles"] = [dict(bar) for bar in cached_payload["candles"]]
            cached_payload["requested_interval"] = raw_iv
            cached_payload["cached"] = True
            return cached_payload

        is_option_request = inst_upper in ("CE", "PE", "OPT", "OPTION")

        async def _build_free_preview_response(fallback_reason_flag: bool) -> Dict[str, Any]:
            free_cache_key = f"FREE:{meta['symbol']}:{inst_upper}:{norm_iv}:::{pagination_key}"
            free_cached = CANDLE_API_RESPONSE_CACHE.get(free_cache_key)
            if (
                free_cached
                and (time.monotonic() - free_cached[0]) < api_ttl
                and free_cached[1].get("candles")
            ):
                p = dict(free_cached[1])
                p["candles"] = [dict(bar) for bar in p["candles"]]
                p["requested_interval"] = raw_iv
                p["requested_instrument"] = inst_upper
                p["fallback_used"] = fallback_reason_flag or bool(p.get("fallback_used"))
                p["cached"] = True
                return p

            free_candles = await _fetch_yfinance_candles(meta, norm_iv)
            free_used_iv = norm_iv
            fb_used = fallback_reason_flag or is_option_request
            if not free_candles and norm_iv != "1D":
                for fb_iv in ("15m", "1D"):
                    if fb_iv == norm_iv:
                        continue
                    try_bars = await _fetch_yfinance_candles(meta, fb_iv)
                    if try_bars:
                        free_candles = try_bars
                        free_used_iv = fb_iv
                        fb_used = True
                        break

            used_is_daily = free_used_iv in ("1D", "1W", "1M")
            source_capped = free_used_iv in ("1m", "3m", "5m", "15m", "30m", "1H", "2H", "4H")
            paged_bars, page_meta = _apply_candle_pagination(
                free_candles,
                before_ts=before_ts,
                from_date=clean_from_date,
                to_date=clean_to_date,
                limit=limit,
                is_daily=used_is_daily,
                history_capped_by_source=source_capped,
                target_lookback_days=_target_lookback_days_for_interval(free_used_iv),
            )
            free_payload = {
                "source": ("BHAVCOPY_EOD" if is_bhavcopy_window() else "YAHOO_NSE_DELAYED") if free_candles else "FREE_PREVIEW",
                "feed_status": "GREEN_DELAYED" if free_candles else "FALLBACK",
                "delayed_feed": bool(free_candles),
                "symbol": meta["symbol"],
                "instrument": "SPOT" if is_option_request else inst_upper,
                "instrument_key": _to_yfinance_symbol(meta["symbol"]),
                "interval": free_used_iv,
                "requested_interval": raw_iv,
                "requested_instrument": inst_upper,
                "fallback_used": fb_used,
                "cached": False,
                "candles": paged_bars,
                **page_meta,
            }
            if free_candles:
                _set_bounded_cache(
                    CANDLE_API_RESPONSE_CACHE,
                    free_cache_key,
                    time.monotonic(),
                    {
                        **free_payload,
                        "candles": [dict(bar) for bar in paged_bars],
                    },
                    ttl_default=900.0,
                    max_entries=MAX_CANDLE_API_RESPONSE_CACHE_ENTRIES,
                )
            return free_payload

        if not effective_tok:
            return await _build_free_preview_response(fallback_reason_flag=False)

        resolved_opt_key: Optional[str] = explicit_key or direct_fo_key
        if not resolved_opt_key and is_option_request:
            opt_side = inst_upper if inst_upper in ("CE", "PE") else None
            if opt_side is None and direct_fo_key:
                direct_fo_upper = str(direct_fo_key).strip().upper()
                if direct_fo_upper.endswith("CE"):
                    opt_side = "CE"
                elif direct_fo_upper.endswith("PE"):
                    opt_side = "PE"
            try:
                oc_data = await build_live_option_chain(
                    symbol=meta["symbol"], expiry=expiry
                )
                rows = (
                    oc_data.get("rows")
                    or oc_data.get("chain")
                    or oc_data.get("data")
                    or oc_data.get("strikes")
                    or []
                )

                def _extract_key(obj: Any) -> Optional[str]:
                    if not isinstance(obj, dict):
                        return None
                    for k in (
                        "instrument_key",
                        "instrumentKey",
                        "option_instrument_key",
                        "token",
                        "instrument_token",
                        "key",
                    ):
                        val = obj.get(k)
                        if val and str(val).strip():
                            return str(val).strip()
                    for sub_k in (
                        "market_data",
                        "mkt",
                        "quote",
                        "data",
                        "option",
                        "contract",
                    ):
                        sub = obj.get(sub_k)
                        if isinstance(sub, dict):
                            found = _extract_key(sub)
                            if found:
                                return found
                    return None

                if opt_side == "CE":
                    side_candidates = [("call", "CE"), ("ce", "CE"), ("CE", "CE")]
                elif opt_side == "PE":
                    side_candidates = [("put", "PE"), ("pe", "PE"), ("PE", "PE")]
                else:
                    side_candidates = [
                        ("call", "CE"),
                        ("put", "PE"),
                        ("ce", "CE"),
                        ("pe", "PE"),
                    ]

                ordered_rows = rows
                if resolved_strike is None and rows:
                    spot_ref = float(oc_data.get("spot_price") or 0.0)
                    if spot_ref > 0:
                        ordered_rows = sorted(
                            [r for r in rows if isinstance(r, dict)],
                            key=lambda r: abs(
                                float(r.get("strike_price") or r.get("strike") or 0.0)
                                - spot_ref
                            ),
                        )

                for row in ordered_rows:
                    if not isinstance(row, dict):
                        continue
                    row_strike = row.get("strike_price") or row.get("strike")
                    if resolved_strike is not None and row_strike is not None:
                        try:
                            if abs(float(row_strike) - float(resolved_strike)) > 1e-6:
                                continue
                        except Exception:
                            continue

                    found_key: Optional[str] = None
                    for side_key, _ in side_candidates:
                        found_key = _extract_key(row.get(side_key))
                        if found_key:
                            break

                    if found_key:
                        resolved_opt_key = found_key
                        break
            except Exception as e:
                if _is_auth_error(e):
                    print(f"[CANDLES_AUTH_FALLBACK] symbol={meta['symbol']} source=FREE_PREVIEW")
                    return await _build_free_preview_response(fallback_reason_flag=True)
                print("OPT_KEY_ERR:", repr(e))

            if not resolved_opt_key:
                try:
                    client = await get_http_client()
                    _, _, exp_contracts = await resolve_symbol_expiries(
                        client, meta["instrument_key"], expiry
                    )
                    opt_contracts = [
                        c
                        for c in exp_contracts
                        if (
                            str(c.get("instrument_type", "")).upper()
                            in ("CE", "PE", "OPT", "OPTSTK", "OPTIDX")
                            or str(c.get("option_type", "")).upper() in ("CE", "PE")
                        )
                    ]
                    if opt_side:
                        opt_contracts = [
                            c
                            for c in opt_contracts
                            if (
                                str(c.get("option_type", "")).upper() == opt_side
                                or str(c.get("instrument_type", "")).upper() == opt_side
                            )
                        ]
                    if resolved_strike is not None:
                        exact = [
                            c
                            for c in opt_contracts
                            if c.get("strike_price") is not None
                            and abs(float(c["strike_price"]) - float(resolved_strike)) <= 1e-6
                        ]
                        if exact:
                            opt_contracts = exact
                    if opt_contracts and opt_contracts[0].get("instrument_key"):
                        resolved_opt_key = str(opt_contracts[0]["instrument_key"]).strip()
                except Exception as e:
                    if _is_auth_error(e):
                        print(f"[CANDLES_AUTH_FALLBACK] symbol={meta['symbol']} source=FREE_PREVIEW")
                        return await _build_free_preview_response(fallback_reason_flag=True)
                    print("OPT_CONTRACT_FALLBACK_ERR:", repr(e))

        target_key = resolved_opt_key or meta["instrument_key"]
        raw_iv = str(interval).strip()
        norm_iv = _normalize_candle_interval(raw_iv)

        if is_option_request and not resolved_opt_key:
            used_instrument = "SPOT"
            fallback_used = True
        else:
            used_instrument = inst_upper
            fallback_used = False

        try:
            candles = await _fetch_candles_for_target(
                meta,
                used_instrument,
                target_key,
                norm_iv,
                before_ts=before_ts,
                from_date=clean_from_date,
                to_date_param=clean_to_date,
            )
        except Exception as exc:
            if _is_auth_error(exc):
                print(f"[CANDLES_AUTH_FALLBACK] symbol={meta['symbol']} source=FREE_PREVIEW")
                return await _build_free_preview_response(fallback_reason_flag=True)
            if cached_api_entry and cached_api_entry[1].get("candles"):
                stale_payload = dict(cached_api_entry[1])
                stale_payload["candles"] = [dict(bar) for bar in stale_payload["candles"]]
                stale_payload["requested_interval"] = raw_iv
                stale_payload["cached"] = True
                return stale_payload
            tok_scope = _token_fingerprint(effective_tok)
            range_suffix = f":{before_ts or ''}:{clean_from_date or ''}:{clean_to_date or ''}"
            stale_cc = CANDLE_CACHE.get(f"{tok_scope}:{target_key}:{norm_iv}{range_suffix}")
            if stale_cc and stale_cc[1]:
                candles = [dict(bar) for bar in stale_cc[1]]
            else:
                disk_fallback, _ = await asyncio.to_thread(_disk_cache_load_candles, f"UPSTOX:{target_key}:{norm_iv}")
                if disk_fallback:
                    candles = disk_fallback
                elif _is_rate_limit_error(exc):
                    candles = []
                else:
                    raise
        used_interval = norm_iv
        used_key = target_key

        if not candles:
            if norm_iv == "1W":
                fallback_ivs = ["1D", "15m"]
            elif norm_iv == "1M":
                fallback_ivs = ["1W", "1D"]
            elif norm_iv == "1D":
                fallback_ivs = ["1W", "15m"]
            elif norm_iv in ("1m", "3m"):
                fallback_ivs = ["5m", "1D"]
            else:
                fallback_ivs = ["15m", "1D"]

            for fb_iv in fallback_ivs:
                if fb_iv == norm_iv:
                    continue
                try:
                    fb_candles = await _fetch_candles_for_target(
                        meta, used_instrument, target_key, fb_iv
                    )
                except Exception as exc:
                    if _is_auth_error(exc):
                        print(f"[CANDLES_AUTH_FALLBACK] symbol={meta['symbol']} source=FREE_PREVIEW")
                        return await _build_free_preview_response(fallback_reason_flag=True)
                    raise
                if fb_candles:
                    candles = fb_candles
                    used_interval = fb_iv
                    fallback_used = True
                    break

        if not candles and target_key != meta["instrument_key"]:
            try:
                spot_candles = await _fetch_candles_for_target(
                    meta, "SPOT", meta["instrument_key"], norm_iv
                )
            except Exception as exc:
                if _is_auth_error(exc):
                    print(f"[CANDLES_AUTH_FALLBACK] symbol={meta['symbol']} source=FREE_PREVIEW")
                    return await _build_free_preview_response(fallback_reason_flag=True)
                raise
            if spot_candles:
                candles = spot_candles
                used_instrument = "SPOT"
                used_key = meta["instrument_key"]
                fallback_used = True

        if not candles and inst_upper != "FUT" and meta.get("symbol") != "INDIAVIX":
            try:
                client = await get_http_client()
                _, _, fut_contracts = await resolve_symbol_expiries(
                    client, meta["instrument_key"], expiry
                )
                fut_list = [
                    c
                    for c in fut_contracts
                    if str(c.get("instrument_type", "")).upper()
                    in ("FUT", "FUTIDX", "FUTSTK")
                ]
                fut_list.sort(key=lambda c: str(c.get("expiry", "")))
                if fut_list and fut_list[0].get("instrument_key"):
                    fut_key = str(fut_list[0]["instrument_key"])
                    for try_iv in ([norm_iv] if norm_iv == "1D" else [norm_iv, "1D"]):
                        fb_candles = await _fetch_candles_for_target(
                            meta, "FUT", fut_key, try_iv
                        )
                        if fb_candles:
                            candles = fb_candles
                            used_interval = try_iv
                            used_instrument = "FUT"
                            used_key = fut_key
                            fallback_used = True
                            break
            except Exception as e:
                if _is_auth_error(e):
                    print(f"[CANDLES_AUTH_FALLBACK] symbol={meta['symbol']} source=FREE_PREVIEW")
                    return await _build_free_preview_response(fallback_reason_flag=True)
                print("FUT_FALLBACK_ERR:", repr(e))

        if not candles:
            print(
                f"[API_CANDLES_EMPTY] symbol={meta.get('symbol')} requested_iv={raw_iv} norm_iv={norm_iv} instrument={used_instrument} key={used_key}"
            )

        _, disk_meta_final = await asyncio.to_thread(_disk_cache_load_candles, f"UPSTOX:{used_key}:{used_interval}")
        used_is_daily = used_interval in ("1D", "1W", "1M")
        paged_candles, page_meta = _apply_candle_pagination(
            candles,
            before_ts=before_ts,
            from_date=clean_from_date,
            to_date=clean_to_date,
            limit=limit,
            is_daily=used_is_daily,
            history_capped_by_source=bool(disk_meta_final.get("history_capped")),
            target_lookback_days=_target_lookback_days_for_interval(used_interval),
        )

        response_payload = {
            "source": "UPSTOX_LIVE",
            "symbol": meta["symbol"],
            "instrument": used_instrument,
            "instrument_key": used_key,
            "interval": used_interval,
            "requested_interval": raw_iv,
            "requested_instrument": inst_upper,
            "fallback_used": fallback_used,
            "cached": False,
            "candles": paged_candles,
            **page_meta,
        }
        if paged_candles:
            _set_bounded_cache(
                CANDLE_API_RESPONSE_CACHE,
                api_cache_key,
                time.monotonic(),
                {
                    **response_payload,
                    "candles": [dict(bar) for bar in paged_candles],
                },
                ttl_default=900.0,
                max_entries=MAX_CANDLE_API_RESPONSE_CACHE_ENTRIES,
            )
        return response_payload
    finally:
        _UPSTOX_TOKEN_CTX.reset(ctx_reset)
        candles_sem.release()


# =====================================================================
# Chartink-Style Dynamic Scanner Engine
# =====================================================================


class ScannerOperand(BaseModel):
    kind: str = Field("indicator", max_length=16)
    timeframe: str = Field("1D", max_length=16)
    metric: str = Field("close", max_length=32)
    period: int = Field(20, ge=1, le=250)
    offset: int = Field(0, ge=0, le=100)
    value: float = Field(0.0)
    multiplier: float = Field(1.0)
    add: float = Field(0.0)


class ScannerCondition(BaseModel):
    enabled: bool = True
    logic_to_next: str = Field("AND", max_length=8)
    left: ScannerOperand
    operator: str = Field("gt", max_length=32)
    right: ScannerOperand


class ScannerRunRequest(BaseModel):
    segment: str = Field("FNO_STOCKS", max_length=24)
    match_mode: str = Field("ALL", max_length=8)
    conditions: List[ScannerCondition] = Field(default_factory=list)
    limit: int = Field(50, ge=1, le=250)


_VALID_SCANNER_METRICS: Set[str] = {
    "open", "high", "low", "close", "volume", "range", "vwap", "hh", "highest_high", "sma", "ema", "rsi"
}
_VALID_SCANNER_OPERATORS: Set[str] = {
    "gt", ">", "lt", "<", "gte", ">=", "lte", "<=", "eq", "==",
    "cross_above", "crosses_above", "cross_below", "crosses_below"
}


def _normalize_tf(tf: str) -> str:
    raw = str(tf or "1D").strip()
    norm = _normalize_candle_interval(raw)
    if norm in ("1D", "1W", "1M", "4H", "2H", "1H", "30m", "15m", "5m", "3m", "1m"):
        return norm
    return "1D"


def _calc_sma(values: List[float], period: int, idx: int) -> Optional[float]:
    if idx < 0 or idx >= len(values) or idx + 1 < period:
        return None
    window = values[idx + 1 - period : idx + 1]
    return sum(window) / float(period)


def _calc_hh(highs: List[float], period: int, idx: int) -> Optional[float]:
    if idx < 0 or idx >= len(highs) or idx + 1 < period:
        return None
    window = highs[idx + 1 - period : idx + 1]
    return max(window) if window else None


def _calc_ema(values: List[float], period: int, idx: int) -> Optional[float]:
    if idx < 0 or idx >= len(values) or len(values) < period:
        return None
    k = 2.0 / (period + 1.0)
    ema = sum(values[:period]) / float(period)
    for i in range(period, idx + 1):
        ema = (values[i] - ema) * k + ema
    return ema


def _calc_rsi(closes: List[float], period: int, idx: int) -> Optional[float]:
    if idx < period or idx >= len(closes):
        return None
    gains: List[float] = []
    losses: List[float] = []
    for i in range(1, idx + 1):
        diff = closes[i] - closes[i - 1]
        gains.append(max(diff, 0.0))
        losses.append(max(-diff, 0.0))
    if len(gains) < period:
        return None
    avg_gain = sum(gains[:period]) / period
    avg_loss = sum(losses[:period]) / period
    for i in range(period, len(gains)):
        avg_gain = (avg_gain * (period - 1) + gains[i]) / period
        avg_loss = (avg_loss * (period - 1) + losses[i]) / period
    if avg_loss == 0:
        return 100.0
    rs = avg_gain / avg_loss
    return 100.0 - (100.0 / (1.0 + rs))


def _calc_vwap_series(candles: List[Dict[str, Any]]) -> List[float]:
    cum_pv = 0.0
    cum_vol = 0.0
    out: List[float] = []
    for c in candles:
        tp = (float(c["high"]) + float(c["low"]) + float(c["close"])) / 3.0
        vol = float(c.get("volume") or 0.0)
        cum_pv += tp * vol
        cum_vol += vol
        out.append((cum_pv / cum_vol) if cum_vol > 0 else float(c["close"]))
    return out


def _eval_operand_series(
    candles_by_tf: Dict[str, List[Dict[str, Any]]],
    op: ScannerOperand,
) -> List[Optional[float]]:
    if op.kind.lower() == "number":
        val = float(op.value) * float(op.multiplier) + float(op.add)
        return [val]

    tf = _normalize_tf(op.timeframe)
    candles = candles_by_tf.get(tf) or []
    n = len(candles)
    if n == 0:
        return []

    metric = str(op.metric or "close").strip().lower()
    opens = [float(c["open"]) for c in candles]
    highs = [float(c["high"]) for c in candles]
    lows = [float(c["low"]) for c in candles]
    closes = [float(c["close"]) for c in candles]
    volumes = [float(c.get("volume") or 0.0) for c in candles]
    ranges = [float(c["high"]) - float(c["low"]) for c in candles]
    vwaps = _calc_vwap_series(candles) if metric == "vwap" else []

    series: List[Optional[float]] = [None] * n
    for i in range(n):
        src_idx = i - int(op.offset or 0)
        if src_idx < 0:
            continue

        raw_val: Optional[float] = None
        if metric == "open":
            raw_val = opens[src_idx]
        elif metric == "high":
            raw_val = highs[src_idx]
        elif metric == "low":
            raw_val = lows[src_idx]
        elif metric == "close":
            raw_val = closes[src_idx]
        elif metric == "volume":
            raw_val = volumes[src_idx]
        elif metric == "range":
            raw_val = ranges[src_idx]
        elif metric == "vwap":
            raw_val = vwaps[src_idx] if src_idx < len(vwaps) else None
        elif metric in ("hh", "highest_high"):
            raw_val = _calc_hh(highs, int(op.period or 20), src_idx)
        elif metric == "sma":
            raw_val = _calc_sma(closes, int(op.period or 20), src_idx)
        elif metric == "ema":
            raw_val = _calc_ema(closes, int(op.period or 20), src_idx)
        elif metric == "rsi":
            raw_val = _calc_rsi(closes, int(op.period or 14), src_idx)

        if raw_val is not None:
            series[i] = raw_val * float(op.multiplier) + float(op.add)

    return series


def _compare_values(
    op_code: str,
    l_curr: Optional[float],
    r_curr: Optional[float],
    l_prev: Optional[float],
    r_prev: Optional[float],
) -> bool:
    if l_curr is None or r_curr is None:
        return False

    code = str(op_code or "gt").strip().lower()
    if code in ("gt", ">"):
        return l_curr > r_curr
    if code in ("lt", "<"):
        return l_curr < r_curr
    if code in ("gte", ">="):
        return l_curr >= r_curr
    if code in ("lte", "<="):
        return l_curr <= r_curr
    if code in ("eq", "=="):
        return abs(l_curr - r_curr) <= 1e-6
    if code in ("cross_above", "crosses_above"):
        if l_prev is None or r_prev is None:
            return False
        return l_prev <= r_prev and l_curr > r_curr
    if code in ("cross_below", "crosses_below"):
        if l_prev is None or r_prev is None:
            return False
        return l_prev >= r_prev and l_curr < r_curr
    return False


def _evaluate_condition(
    candles_by_tf: Dict[str, List[Dict[str, Any]]],
    cond: ScannerCondition,
) -> bool:
    if not cond.enabled:
        return True

    l_series = _eval_operand_series(candles_by_tf, cond.left)
    r_series = _eval_operand_series(candles_by_tf, cond.right)
    if not l_series or not r_series:
        return False

    l_curr = l_series[-1]
    l_prev = l_series[-2] if len(l_series) >= 2 else None

    if len(r_series) == 1:
        r_curr = r_series[0]
        r_prev = r_series[0]
    else:
        r_curr = r_series[-1]
        r_prev = r_series[-2] if len(r_series) >= 2 else None

    return _compare_values(cond.operator, l_curr, r_curr, l_prev, r_prev)


def _has_fresh_scanner_cache(meta: Dict[str, Any], tf: str) -> bool:
    norm_tf = _normalize_tf(tf)
    tok_scope = _token_fingerprint(resolve_effective_upstox_token())
    cache_key = (tok_scope, meta["symbol"], norm_tf)
    now_ts = time.monotonic()
    cached = SCANNER_CACHE.get(cache_key)
    if cached and cached[1] and (now_ts - cached[0]) < SCANNER_CACHE_TTL_SEC:
        return True
    cc_key = f"{tok_scope}:{meta['instrument_key']}:{norm_tf}"
    cc_entry = CANDLE_CACHE.get(cc_key)
    if cc_entry and cc_entry[1] and (now_ts - cc_entry[0]) < SCANNER_CACHE_TTL_SEC:
        _set_bounded_cache(
            SCANNER_CACHE,
            cache_key,
            cc_entry[0],
            [dict(bar) for bar in cc_entry[1]],
            ttl_default=SCANNER_CACHE_TTL_SEC,
            max_entries=MAX_SCANNER_CACHE_ENTRIES,
        )
        return True
    return False


def _get_cached_only_candles(meta: Dict[str, Any], tf: str) -> List[Dict[str, Any]]:
    norm_tf = _normalize_tf(tf)
    tok_scope = _token_fingerprint(resolve_effective_upstox_token())
    cache_key = (tok_scope, meta["symbol"], norm_tf)
    cached = SCANNER_CACHE.get(cache_key)
    if cached and cached[1]:
        return cached[1]
    cc_key = f"{tok_scope}:{meta['instrument_key']}:{norm_tf}"
    cc_entry = CANDLE_CACHE.get(cc_key)
    if cc_entry and cc_entry[1]:
        bars = [dict(bar) for bar in cc_entry[1]]
        _set_bounded_cache(
            SCANNER_CACHE,
            cache_key,
            cc_entry[0],
            bars,
            ttl_default=SCANNER_CACHE_TTL_SEC,
            max_entries=MAX_SCANNER_CACHE_ENTRIES,
        )
        return bars
    return []


async def _get_cached_candles(
    meta: Dict[str, Any],
    tf: str,
    allow_live: bool = True,
    allow_stale_on_error: bool = True,
) -> List[Dict[str, Any]]:
    norm_tf = _normalize_tf(tf)
    tok_scope = _token_fingerprint(resolve_effective_upstox_token())
    cache_key = (tok_scope, meta["symbol"], norm_tf)
    now_ts = time.monotonic()
    cached = SCANNER_CACHE.get(cache_key)
    if cached and cached[1] and (now_ts - cached[0]) < SCANNER_CACHE_TTL_SEC:
        return cached[1]

    cc_key = f"{tok_scope}:{meta['instrument_key']}:{norm_tf}"
    cc_entry = CANDLE_CACHE.get(cc_key)
    if cc_entry and cc_entry[1] and (now_ts - cc_entry[0]) < SCANNER_CACHE_TTL_SEC:
        bars = [dict(bar) for bar in cc_entry[1]]
        _set_bounded_cache(
            SCANNER_CACHE,
            cache_key,
            cc_entry[0],
            bars,
            ttl_default=SCANNER_CACHE_TTL_SEC,
            max_entries=MAX_SCANNER_CACHE_ENTRIES,
        )
        return bars

    if not allow_live:
        return _get_cached_only_candles(meta, norm_tf) if allow_stale_on_error else []

    try:
        candles = await _fetch_candles_for_target(
            meta, "SPOT", meta["instrument_key"], norm_tf
        )
        if candles:
            _set_bounded_cache(
                SCANNER_CACHE,
                cache_key,
                time.monotonic(),
                candles,
                ttl_default=SCANNER_CACHE_TTL_SEC,
                max_entries=MAX_SCANNER_CACHE_ENTRIES,
            )
        return candles
    except Exception as exc:
        if _is_auth_error(exc):
            raise
        if allow_stale_on_error:
            stale = _get_cached_only_candles(meta, norm_tf)
            if stale:
                return stale
        raise


def _has_fresh_free_scanner_cache(meta: Dict[str, Any], tf: str) -> bool:
    norm_tf = _normalize_tf(tf)
    sym = meta["symbol"]
    now_ts = time.monotonic()
    cached = FREE_SCANNER_CACHE.get((sym, norm_tf))
    if cached and cached[1] and (now_ts - cached[0]) < SCANNER_CACHE_TTL_SEC:
        return True
    fc_entry = FREE_CANDLE_CACHE.get(f"FREE:{sym}:{norm_tf}")
    if fc_entry and fc_entry[1] and (now_ts - fc_entry[0]) < SCANNER_CACHE_TTL_SEC:
        _set_bounded_cache(
            FREE_SCANNER_CACHE,
            (sym, norm_tf),
            fc_entry[0],
            [dict(bar) for bar in fc_entry[1]],
            ttl_default=SCANNER_CACHE_TTL_SEC,
            max_entries=MAX_FREE_SCANNER_CACHE_ENTRIES,
        )
        return True
    return False


def _get_cached_free_only_candles(meta: Dict[str, Any], tf: str) -> List[Dict[str, Any]]:
    norm_tf = _normalize_tf(tf)
    sym = meta["symbol"]
    cached = FREE_SCANNER_CACHE.get((sym, norm_tf))
    if cached and cached[1]:
        return cached[1]
    fc_entry = FREE_CANDLE_CACHE.get(f"FREE:{sym}:{norm_tf}")
    if fc_entry and fc_entry[1]:
        bars = [dict(bar) for bar in fc_entry[1]]
        _set_bounded_cache(
            FREE_SCANNER_CACHE,
            (sym, norm_tf),
            fc_entry[0],
            bars,
            ttl_default=SCANNER_CACHE_TTL_SEC,
            max_entries=MAX_FREE_SCANNER_CACHE_ENTRIES,
        )
        return bars
    return []


async def _get_cached_free_candles(
    meta: Dict[str, Any],
    tf: str,
    allow_live: bool = True,
    allow_stale_on_error: bool = True,
) -> List[Dict[str, Any]]:
    norm_tf = _normalize_tf(tf)
    sym = meta["symbol"]
    cache_key = (sym, norm_tf)
    now_ts = time.monotonic()
    cached = FREE_SCANNER_CACHE.get(cache_key)
    if cached and cached[1] and (now_ts - cached[0]) < SCANNER_CACHE_TTL_SEC:
        return cached[1]

    fc_entry = FREE_CANDLE_CACHE.get(f"FREE:{sym}:{norm_tf}")
    if fc_entry and fc_entry[1] and (now_ts - fc_entry[0]) < SCANNER_CACHE_TTL_SEC:
        bars = [dict(bar) for bar in fc_entry[1]]
        _set_bounded_cache(
            FREE_SCANNER_CACHE,
            cache_key,
            fc_entry[0],
            bars,
            ttl_default=SCANNER_CACHE_TTL_SEC,
            max_entries=MAX_FREE_SCANNER_CACHE_ENTRIES,
        )
        return bars

    if not allow_live:
        return _get_cached_free_only_candles(meta, norm_tf) if allow_stale_on_error else []

    try:
        candles = await _fetch_yfinance_candles(meta, norm_tf)
        if candles:
            _set_bounded_cache(
                FREE_SCANNER_CACHE,
                cache_key,
                time.monotonic(),
                candles,
                ttl_default=SCANNER_CACHE_TTL_SEC,
                max_entries=MAX_FREE_SCANNER_CACHE_ENTRIES,
            )
        return candles
    except Exception:
        if allow_stale_on_error:
            stale = _get_cached_free_only_candles(meta, norm_tf)
            if stale:
                return stale
        return []


def _build_stock_summary(
    meta: Dict[str, Any],
    daily_candles: List[Dict[str, Any]],
    fallback_candles: Optional[List[Dict[str, Any]]] = None,
) -> Dict[str, Any]:
    ltp = 0.0
    prev_close = 0.0
    chg_pct = 0.0
    vol = 0
    range_today = 0.0
    range_1d = 0.0

    if daily_candles:
        last_c = daily_candles[-1]
        ltp = float(last_c["close"])
        vol = int(last_c.get("volume") or 0)
        range_today = round(float(last_c["high"]) - float(last_c["low"]), 2)
        if len(daily_candles) >= 2:
            prev_c = daily_candles[-2]
            prev_close = float(prev_c["close"])
            range_1d = round(float(prev_c["high"]) - float(prev_c["low"]), 2)
            if prev_close > 0:
                chg_pct = round(((ltp - prev_close) / prev_close) * 100.0, 2)
    elif fallback_candles:
        by_day: Dict[str, List[Dict[str, Any]]] = {}
        for bar in fallback_candles:
            t_val = bar.get("time")
            if isinstance(t_val, (int, float)):
                day_key = datetime.fromtimestamp(int(t_val), tz=IST).strftime("%Y-%m-%d")
            else:
                day_key = str(t_val or "")[:10]
            if day_key:
                by_day.setdefault(day_key, []).append(bar)

        sorted_days = sorted(by_day.keys())
        if sorted_days:
            today_bars = by_day[sorted_days[-1]]
            ltp = float(today_bars[-1]["close"])
            vol = sum(int(b.get("volume") or 0) for b in today_bars)
            range_today = round(
                max(float(b["high"]) for b in today_bars)
                - min(float(b["low"]) for b in today_bars),
                2,
            )
            if len(sorted_days) >= 2:
                prev_bars = by_day[sorted_days[-2]]
                prev_close = float(prev_bars[-1]["close"])
                range_1d = round(
                    max(float(b["high"]) for b in prev_bars)
                    - min(float(b["low"]) for b in prev_bars),
                    2,
                )
            else:
                prev_close = float(today_bars[0]["open"])
            if prev_close > 0:
                chg_pct = round(((ltp - prev_close) / prev_close) * 100.0, 2)

    return {
        "symbol": meta["symbol"],
        "name": meta["name"],
        "segment": meta["segment"],
        "ltp": round(ltp, 2),
        "prev_close": round(prev_close, 2),
        "chg_pct": chg_pct,
        "volume": vol,
        "range_today": range_today,
        "range_1d": range_1d,
    }


@app.get("/api/scanner/meta")
def get_scanner_meta():
    return {
        "segments": ["FNO_STOCKS", "FNO_INDICES", "ALL_FNO"],
        "timeframes": ["1D", "1W", "1M", "1H", "15m", "5m", "1m"],
        "metrics": [
            "close",
            "open",
            "high",
            "low",
            "volume",
            "range",
            "hh",
            "sma",
            "ema",
            "rsi",
            "vwap",
        ],
        "operators": [
            {"id": "gt", "label": "Greater than (>)"},
            {"id": "lt", "label": "Less than (<)"},
            {"id": "gte", "label": "Greater or equal (>=)"},
            {"id": "lte", "label": "Less or equal (<=)"},
            {"id": "eq", "label": "Equal (=)"},
            {"id": "cross_above", "label": "Crosses Above"},
            {"id": "cross_below", "label": "Crosses Below"},
        ],
    }


@app.get("/api/scanner/presets")
def get_scanner_presets():
    nr7_conditions = [
        {
            "enabled": True,
            "logic_to_next": "AND",
            "left": {
                "kind": "indicator",
                "timeframe": "1D",
                "metric": "range",
                "period": 20,
                "offset": 0,
                "multiplier": 1.0,
                "add": 0.0,
            },
            "operator": "gt",
            "right": {
                "kind": "indicator",
                "timeframe": "1D",
                "metric": "range",
                "period": 20,
                "offset": d,
                "multiplier": 1.0,
                "add": 0.0,
            },
        }
        for d in range(1, 8)
    ] + [
        {
            "enabled": True,
            "logic_to_next": "AND",
            "left": {
                "kind": "indicator",
                "timeframe": "1D",
                "metric": "close",
                "period": 20,
                "offset": 0,
                "multiplier": 1.0,
                "add": 0.0,
            },
            "operator": "gt",
            "right": {
                "kind": "indicator",
                "timeframe": "1D",
                "metric": "open",
                "period": 20,
                "offset": 0,
                "multiplier": 1.0,
                "add": 0.0,
            },
        },
        {
            "enabled": True,
            "logic_to_next": "AND",
            "left": {
                "kind": "indicator",
                "timeframe": "1D",
                "metric": "close",
                "period": 20,
                "offset": 0,
                "multiplier": 1.0,
                "add": 0.0,
            },
            "operator": "gt",
            "right": {
                "kind": "indicator",
                "timeframe": "1D",
                "metric": "close",
                "period": 20,
                "offset": 1,
                "multiplier": 1.0,
                "add": 0.0,
            },
        },
        {
            "enabled": True,
            "logic_to_next": "AND",
            "left": {
                "kind": "indicator",
                "timeframe": "1W",
                "metric": "close",
                "period": 20,
                "offset": 0,
                "multiplier": 1.0,
                "add": 0.0,
            },
            "operator": "gt",
            "right": {
                "kind": "indicator",
                "timeframe": "1W",
                "metric": "open",
                "period": 20,
                "offset": 0,
                "multiplier": 1.0,
                "add": 0.0,
            },
        },
        {
            "enabled": True,
            "logic_to_next": "AND",
            "left": {
                "kind": "indicator",
                "timeframe": "1M",
                "metric": "close",
                "period": 20,
                "offset": 0,
                "multiplier": 1.0,
                "add": 0.0,
            },
            "operator": "gt",
            "right": {
                "kind": "indicator",
                "timeframe": "1M",
                "metric": "open",
                "period": 20,
                "offset": 0,
                "multiplier": 1.0,
                "add": 0.0,
            },
        },
        {
            "enabled": True,
            "logic_to_next": "AND",
            "left": {
                "kind": "indicator",
                "timeframe": "1D",
                "metric": "volume",
                "period": 20,
                "offset": 1,
                "multiplier": 1.0,
                "add": 0.0,
            },
            "operator": "gt",
            "right": {
                "kind": "number",
                "timeframe": "1D",
                "metric": "close",
                "period": 20,
                "offset": 0,
                "value": 10000.0,
                "multiplier": 1.0,
                "add": 0.0,
            },
        },
        {
            "enabled": True,
            "logic_to_next": "AND",
            "left": {
                "kind": "indicator",
                "timeframe": "1D",
                "metric": "sma",
                "period": 20,
                "offset": 0,
                "multiplier": 1.0,
                "add": 0.0,
            },
            "operator": "gt",
            "right": {
                "kind": "indicator",
                "timeframe": "1D",
                "metric": "sma",
                "period": 40,
                "offset": 0,
                "multiplier": 1.0,
                "add": 0.0,
            },
        },
        {
            "enabled": True,
            "logic_to_next": "AND",
            "left": {
                "kind": "indicator",
                "timeframe": "1D",
                "metric": "sma",
                "period": 40,
                "offset": 0,
                "multiplier": 1.0,
                "add": 0.0,
            },
            "operator": "gt",
            "right": {
                "kind": "indicator",
                "timeframe": "1D",
                "metric": "sma",
                "period": 60,
                "offset": 0,
                "multiplier": 1.0,
                "add": 0.0,
            },
        },
        {
            "enabled": True,
            "logic_to_next": "AND",
            "left": {
                "kind": "indicator",
                "timeframe": "1D",
                "metric": "volume",
                "period": 20,
                "offset": 0,
                "multiplier": 1.0,
                "add": 0.0,
            },
            "operator": "gt",
            "right": {
                "kind": "indicator",
                "timeframe": "1D",
                "metric": "volume",
                "period": 20,
                "offset": 1,
                "multiplier": 1.25,
                "add": 0.0,
            },
        },
    ]

    m_pattern_conditions = [
        {
            "enabled": True,
            "logic_to_next": "AND",
            "left": {
                "kind": "indicator",
                "timeframe": "15m",
                "metric": "high",
                "period": 20,
                "offset": 6,
                "multiplier": 1.0,
                "add": 0.0,
            },
            "operator": "gt",
            "right": {
                "kind": "indicator",
                "timeframe": "15m",
                "metric": "low",
                "period": 20,
                "offset": 4,
                "multiplier": 1.0,
                "add": 0.0,
            },
        },
        {
            "enabled": True,
            "logic_to_next": "AND",
            "left": {
                "kind": "indicator",
                "timeframe": "15m",
                "metric": "low",
                "period": 20,
                "offset": 4,
                "multiplier": 1.0,
                "add": 0.0,
            },
            "operator": "lt",
            "right": {
                "kind": "indicator",
                "timeframe": "15m",
                "metric": "high",
                "period": 20,
                "offset": 2,
                "multiplier": 1.0,
                "add": 0.0,
            },
        },
        {
            "enabled": True,
            "logic_to_next": "AND",
            "left": {
                "kind": "indicator",
                "timeframe": "15m",
                "metric": "high",
                "period": 20,
                "offset": 1,
                "multiplier": 1.0,
                "add": 0.0,
            },
            "operator": "lt",
            "right": {
                "kind": "indicator",
                "timeframe": "15m",
                "metric": "high",
                "period": 20,
                "offset": 2,
                "multiplier": 1.0,
                "add": 0.0,
            },
        },
        {
            "enabled": True,
            "logic_to_next": "AND",
            "left": {
                "kind": "indicator",
                "timeframe": "15m",
                "metric": "close",
                "period": 20,
                "offset": 0,
                "multiplier": 1.0,
                "add": 0.0,
            },
            "operator": "lt",
            "right": {
                "kind": "indicator",
                "timeframe": "15m",
                "metric": "low",
                "period": 20,
                "offset": 4,
                "multiplier": 1.0,
                "add": 0.0,
            },
        },
        {
            "enabled": True,
            "logic_to_next": "AND",
            "left": {
                "kind": "indicator",
                "timeframe": "15m",
                "metric": "volume",
                "period": 20,
                "offset": 0,
                "multiplier": 1.0,
                "add": 0.0,
            },
            "operator": "gt",
            "right": {
                "kind": "indicator",
                "timeframe": "15m",
                "metric": "volume",
                "period": 20,
                "offset": 1,
                "multiplier": 1.0,
                "add": 0.0,
            },
        },
    ]

    return {
        "presets": [
            {
                "id": "nr7_bullish_breakout",
                "name": "NR7 Range Expansion + SMA + Volume Surge",
                "segment": "FNO_STOCKS",
                "match_mode": "ALL",
                "conditions": nr7_conditions,
            },
            {
                "id": "m_pattern_breakdown_15m",
                "name": "M-Pattern Breakdown + Volume (15m)",
                "segment": "FNO_STOCKS",
                "match_mode": "ALL",
                "conditions": m_pattern_conditions,
            },
            {
                "id": "ema_20_50_cross",
                "name": "15m EMA(20) Crosses Above EMA(50)",
                "segment": "FNO_STOCKS",
                "match_mode": "ALL",
                "conditions": [
                    {
                        "enabled": True,
                        "logic_to_next": "AND",
                        "left": {
                            "kind": "indicator",
                            "timeframe": "15m",
                            "metric": "ema",
                            "period": 20,
                            "offset": 0,
                            "multiplier": 1.0,
                            "add": 0.0,
                        },
                        "operator": "cross_above",
                        "right": {
                            "kind": "indicator",
                            "timeframe": "15m",
                            "metric": "ema",
                            "period": 50,
                            "offset": 0,
                            "multiplier": 1.0,
                            "add": 0.0,
                        },
                    }
                ],
            },
        ]
    }


def _build_scanner_coalesce_key(
    auth_scope: str,
    seg: str,
    mode_norm: str,
    conditions: List[ScannerCondition],
) -> str:
    canonical_conds = []
    for c in conditions:
        if not c.enabled:
            continue
        canonical_conds.append(
            {
                "logic": str(c.logic_to_next or "AND").strip().upper(),
                "op": str(c.operator or "gt").strip().lower(),
                "l": {
                    "k": str(c.left.kind or "indicator").strip().lower(),
                    "tf": _normalize_tf(c.left.timeframe),
                    "m": str(c.left.metric or "close").strip().lower(),
                    "p": int(c.left.period),
                    "o": int(c.left.offset),
                    "v": float(c.left.value),
                    "mul": float(c.left.multiplier),
                    "add": float(c.left.add),
                },
                "r": {
                    "k": str(c.right.kind or "indicator").strip().lower(),
                    "tf": _normalize_tf(c.right.timeframe),
                    "m": str(c.right.metric or "close").strip().lower(),
                    "p": int(c.right.period),
                    "o": int(c.right.offset),
                    "v": float(c.right.value),
                    "mul": float(c.right.multiplier),
                    "add": float(c.right.add),
                },
            }
        )
    raw_spec = json.dumps(
        {
            "scope": auth_scope,
            "segment": seg,
            "mode": mode_norm,
            "conditions": canonical_conds,
        },
        sort_keys=True,
        separators=(",", ":"),
    )
    return hashlib.sha256(raw_spec.encode("utf-8")).hexdigest()


def _slice_scanner_response(
    base_result: Dict[str, Any], limit: int, coalesced: bool
) -> Dict[str, Any]:
    sliced_matches = [dict(m) for m in (base_result.get("matches") or [])[:limit]]
    return {
        **base_result,
        "matched_count": len(sliced_matches),
        "matches": sliced_matches,
        "coalesced": coalesced,
    }


@app.post("/api/scanner/run")
async def run_dynamic_scanner(
    req: ScannerRunRequest,
    x_upstox_token: Optional[str] = Header(default=None, alias="X-Upstox-Token"),
    x_upstox_session: Optional[str] = Header(default=None, alias="X-Upstox-Session"),
):
    global _ACTIVE_SCANNER_RUNS
    if len(req.conditions) > 25:
        raise HTTPException(status_code=400, detail="Too many scanner conditions (max 25)")
    seg = str(req.segment or "FNO_STOCKS").strip().upper()
    if seg not in ("FNO_STOCKS", "FNO_INDICES", "ALL_FNO"):
        raise HTTPException(status_code=400, detail="Invalid scanner segment")
    mode_norm = str(req.match_mode or "ALL").strip().upper()
    if mode_norm not in ("ALL", "ANY"):
        raise HTTPException(status_code=400, detail="Invalid scanner match_mode")

    for cond in req.conditions:
        if str(cond.logic_to_next or "AND").strip().upper() not in ("AND", "OR"):
            raise HTTPException(status_code=400, detail="Invalid scanner condition logic")
        if str(cond.operator or "gt").strip().lower() not in _VALID_SCANNER_OPERATORS:
            raise HTTPException(status_code=400, detail="Invalid scanner operator")
        for op in (cond.left, cond.right):
            kind_norm = str(op.kind or "indicator").strip().lower()
            if kind_norm not in ("indicator", "number"):
                raise HTTPException(status_code=400, detail="Invalid scanner operand kind")
            if kind_norm == "indicator":
                if str(op.metric or "close").strip().lower() not in _VALID_SCANNER_METRICS:
                    raise HTTPException(status_code=400, detail="Invalid scanner metric")
                _validate_interval_input(op.timeframe)
            for num_val in (op.value, op.multiplier, op.add):
                if not math.isfinite(float(num_val)) or abs(float(num_val)) > 1e12:
                    raise HTTPException(status_code=400, detail="Scanner numeric operand out of bounds")

    effective_tok = resolve_effective_upstox_token(x_upstox_token or x_upstox_session)
    auth_scope = f"LIVE:{_token_fingerprint(effective_tok)}" if effective_tok else "FREE"
    coalesce_key = _build_scanner_coalesce_key(auth_scope, seg, mode_norm, req.conditions)
    inflight_map = _get_scanner_inflight_map()

    existing_fut = inflight_map.get(coalesce_key)
    if existing_fut is not None and not existing_fut.done():
        try:
            shared_result = await asyncio.wait_for(
                asyncio.shield(existing_fut),
                timeout=SCANNER_RUN_TIMEOUT_SEC + SCANNER_QUEUE_TIMEOUT_SEC + 2.0,
            )
            return _slice_scanner_response(shared_result, req.limit, coalesced=True)
        except asyncio.TimeoutError:
            raise HTTPException(
                status_code=429,
                detail="Scanner is currently busy; please retry shortly",
                headers={"Retry-After": "3"},
            )

    if len(inflight_map) >= _MAX_SCANNER_INFLIGHT:
        raise HTTPException(
            status_code=429,
            detail="Scanner queue is full; please retry shortly",
            headers={"Retry-After": "3"},
        )

    loop = asyncio.get_running_loop()
    leader_fut: asyncio.Future = loop.create_future()
    leader_fut.add_done_callback(_consume_future_exception)
    inflight_map[coalesce_key] = leader_fut

    ctx_reset = _UPSTOX_TOKEN_CTX.set(effective_tok or None)
    try:
        scanner_sem = _get_endpoint_semaphore("scanner_run", SCANNER_MAX_CONCURRENT_RUNS)
        try:
            await asyncio.wait_for(scanner_sem.acquire(), timeout=SCANNER_QUEUE_TIMEOUT_SEC)
        except asyncio.TimeoutError:
            raise HTTPException(
                status_code=429,
                detail="Scanner is currently busy; please retry shortly",
                headers={"Retry-After": "3"},
            )

        try:
            await sync_fno_stocks_from_upstox(force=False)

            if seg == "FNO_INDICES":
                universe = FNO_INDICES
            elif seg == "ALL_FNO":
                universe = FNO_INDICES + FNO_STOCKS
            else:
                universe = FNO_STOCKS

            active_conds = [c for c in req.conditions if c.enabled]
            needed_tfs: Set[str] = set()
            for c in active_conds:
                if c.left.kind.lower() != "number":
                    needed_tfs.add(_normalize_tf(c.left.timeframe))
                if c.right.kind.lower() != "number":
                    needed_tfs.add(_normalize_tf(c.right.timeframe))
            if not needed_tfs:
                needed_tfs.add("1D")

            primary_tf = "1D" if "1D" in needed_tfs else sorted(needed_tfs)[0]
            scan_start = time.monotonic()
            deadline = scan_start + SCANNER_RUN_TIMEOUT_SEC

            def _evaluate_stock(candles_by_tf: Dict[str, List[Dict[str, Any]]]) -> bool:
                if not active_conds:
                    return bool(candles_by_tf.get(primary_tf))
                if mode_norm == "ANY":
                    return any(_evaluate_condition(candles_by_tf, c) for c in active_conds)
                acc = _evaluate_condition(candles_by_tf, active_conds[0])
                for idx in range(1, len(active_conds)):
                    prev_logic = str(active_conds[idx - 1].logic_to_next or "AND").upper()
                    curr_res = _evaluate_condition(candles_by_tf, active_conds[idx])
                    if prev_logic == "OR":
                        acc = acc or curr_res
                    else:
                        acc = acc and curr_res
                return acc

            async def _execute_scan(use_free_feed: bool) -> Dict[str, Any]:
                sem = asyncio.Semaphore(SCANNER_CONCURRENCY)
                scanned_symbols: Set[str] = set()
                matched_entries: List[Tuple[Dict[str, Any], Dict[str, List[Dict[str, Any]]]]] = []
                rate_limited_mid_scan = False
                timed_out_early = False
                auth_error: Optional[Exception] = None

                has_fresh_fn = _has_fresh_free_scanner_cache if use_free_feed else _has_fresh_scanner_cache
                cached_only_fn = _get_cached_free_only_candles if use_free_feed else _get_cached_only_candles
                cached_live_fn = _get_cached_free_candles if use_free_feed else _get_cached_candles

                async def _scan_one(meta: Dict[str, Any], live_fetch: bool) -> None:
                    nonlocal rate_limited_mid_scan, auth_error
                    sym = meta["symbol"]
                    if sym in scanned_symbols:
                        return

                    all_cached = all(has_fresh_fn(meta, tf) for tf in needed_tfs)
                    candles_by_tf: Dict[str, List[Dict[str, Any]]] = {}

                    if all_cached or not live_fetch:
                        for tf in needed_tfs:
                            candles_by_tf[tf] = cached_only_fn(meta, tf)
                    else:
                        async with sem:
                            if sym in scanned_symbols:
                                return
                            use_live = not rate_limited_mid_scan and (deadline - time.monotonic()) > 0.75
                            for tf in needed_tfs:
                                if not use_live:
                                    candles_by_tf[tf] = cached_only_fn(meta, tf)
                                    continue
                                try:
                                    candles_by_tf[tf] = await cached_live_fn(
                                        meta, tf, allow_live=True, allow_stale_on_error=True
                                    )
                                except Exception as exc:
                                    if not use_free_feed and _is_auth_error(exc):
                                        auth_error = exc
                                        raise
                                    if _is_rate_limit_error(exc):
                                        rate_limited_mid_scan = True
                                    candles_by_tf[tf] = cached_only_fn(meta, tf)

                    if sym not in scanned_symbols:
                        scanned_symbols.add(sym)
                        if _evaluate_stock(candles_by_tf):
                            matched_entries.append((meta, candles_by_tf))

                for batch_start in range(0, len(universe), SCANNER_BATCH_SIZE):
                    batch = universe[batch_start : batch_start + SCANNER_BATCH_SIZE]
                    remaining = deadline - time.monotonic()
                    if rate_limited_mid_scan or remaining <= 1.0:
                        if remaining <= 1.0:
                            timed_out_early = True
                        for item in universe[batch_start:]:
                            await _scan_one(item, live_fetch=False)
                        break

                    tasks = [
                        asyncio.create_task(_scan_one(item, live_fetch=True)) for item in batch
                    ]
                    try:
                        await asyncio.wait_for(
                            asyncio.gather(*tasks, return_exceptions=True),
                            timeout=remaining,
                        )
                    except asyncio.TimeoutError:
                        timed_out_early = True
                        for t in tasks:
                            if not t.done():
                                t.cancel()
                        await asyncio.gather(*tasks, return_exceptions=True)
                        for item in universe:
                            if item["symbol"] not in scanned_symbols:
                                await _scan_one(item, live_fetch=False)
                        break

                    if auth_error is not None:
                        raise auth_error

                matches: List[Dict[str, Any]] = []
                for meta, candles_by_tf in matched_entries:
                    daily_candles = candles_by_tf.get("1D") or cached_only_fn(meta, "1D")
                    summary = _build_stock_summary(
                        meta,
                        daily_candles,
                        fallback_candles=candles_by_tf.get(primary_tf),
                    )
                    matches.append(summary)

                matches.sort(key=lambda x: abs(float(x.get("chg_pct") or 0.0)), reverse=True)
                top_matches = matches[:250]

                return {
                    "source": "FREE_PREVIEW" if use_free_feed else "UPSTOX_LIVE_SCANNER",
                    "segment": seg,
                    "match_mode": mode_norm,
                    "total_scanned": len(scanned_symbols),
                    "universe_size": len(universe),
                    "matched_count": len(top_matches),
                    "timeframes_used": sorted(needed_tfs),
                    "partial": bool(timed_out_early or rate_limited_mid_scan),
                    "timed_out_early": timed_out_early,
                    "rate_limited": rate_limited_mid_scan,
                    "elapsed_ms": int((time.monotonic() - scan_start) * 1000),
                    "matches": top_matches,
                }

            _ACTIVE_SCANNER_RUNS += 1
            try:
                if not effective_tok:
                    base_result = await _execute_scan(use_free_feed=True)
                else:
                    try:
                        base_result = await _execute_scan(use_free_feed=False)
                    except Exception as exc:
                        if _is_auth_error(exc):
                            print("[SCANNER_AUTH_FALLBACK] Upstox unauthorized; switching scan to FREE_PREVIEW")
                            base_result = await _execute_scan(use_free_feed=True)
                        else:
                            raise
            finally:
                _ACTIVE_SCANNER_RUNS = max(0, _ACTIVE_SCANNER_RUNS - 1)
        finally:
            scanner_sem.release()

        if not leader_fut.done():
            leader_fut.set_result(base_result)
        return _slice_scanner_response(base_result, req.limit, coalesced=False)
    except asyncio.CancelledError:
        if not leader_fut.done():
            leader_fut.set_exception(
                HTTPException(
                    status_code=503,
                    detail="Scanner request interrupted; please retry shortly",
                    headers={"Retry-After": "2"},
                )
            )
        raise
    except Exception as exc:
        if not leader_fut.done():
            leader_fut.set_exception(exc)
        raise
    finally:
        if inflight_map.get(coalesce_key) is leader_fut:
            inflight_map.pop(coalesce_key, None)
        _UPSTOX_TOKEN_CTX.reset(ctx_reset)


# =====================================================================
# Index-Aligned Volume Momentum Scanner (/api/scanner/index-aligned)
# =====================================================================

_INDEX_ALIGNED_SYMBOLS: Set[str] = {"NIFTY", "BANKNIFTY", "SENSEX"}
_INDEX_ALIGNED_TFS: Dict[str, str] = {"15M": "15m", "1H": "1H"}
_INDEX_ALIGNED_DIRECTIONS: Set[str] = {"AUTO", "BULLISH", "BEARISH"}


class IndexAlignedScannerRequest(BaseModel):
    index_symbol: str = Field("NIFTY", max_length=32)
    timeframe: str = Field("15m", max_length=16)
    direction: str = Field("AUTO", max_length=16)
    limit: Any = Field(30)


def _validate_index_aligned_params(
    index_symbol: str,
    timeframe: str,
    direction: str,
    limit: Any,
) -> Tuple[str, str, str, int]:
    idx_sym = str(index_symbol or "").strip().upper()
    if idx_sym not in _INDEX_ALIGNED_SYMBOLS:
        raise HTTPException(
            status_code=400,
            detail="Invalid index_symbol; expected NIFTY, BANKNIFTY, or SENSEX",
        )

    tf_key = str(timeframe or "").strip().upper()
    norm_tf = _INDEX_ALIGNED_TFS.get(tf_key)
    if norm_tf is None:
        raise HTTPException(
            status_code=400,
            detail="Invalid timeframe; expected 15m or 1H",
        )

    dir_norm = str(direction or "").strip().upper()
    if dir_norm not in _INDEX_ALIGNED_DIRECTIONS:
        raise HTTPException(
            status_code=400,
            detail="Invalid direction; expected AUTO, BULLISH, or BEARISH",
        )

    if isinstance(limit, bool):
        raise HTTPException(status_code=400, detail="Invalid limit; expected integer between 1 and 100")
    try:
        if isinstance(limit, float) and not limit.is_integer():
            raise ValueError("non-integer")
        limit_int = int(limit)
    except Exception:
        raise HTTPException(status_code=400, detail="Invalid limit; expected integer between 1 and 100")

    if limit_int < 1 or limit_int > 100:
        raise HTTPException(
            status_code=400,
            detail="Invalid limit; must be between 1 and 100",
        )

    return idx_sym, norm_tf, dir_norm, limit_int


def _candle_ist_date_key(bar: Dict[str, Any]) -> str:
    t_val = bar.get("time")
    if isinstance(t_val, (int, float)):
        return datetime.fromtimestamp(int(t_val), tz=IST).strftime("%Y-%m-%d")
    s_val = str(t_val or "").strip()
    if s_val.isdigit():
        return datetime.fromtimestamp(int(s_val), tz=IST).strftime("%Y-%m-%d")
    return s_val[:10]


def _calc_session_vwap(candles: List[Dict[str, Any]]) -> Optional[float]:
    if not candles:
        return None

    last_day = _candle_ist_date_key(candles[-1])
    session_bars = (
        [c for c in candles if _candle_ist_date_key(c) == last_day]
        if last_day
        else candles
    )

    cum_pv = 0.0
    cum_vol = 0.0
    for c in session_bars:
        vol = float(c.get("volume") or 0.0)
        if vol > 0:
            tp = (float(c["high"]) + float(c["low"]) + float(c["close"])) / 3.0
            cum_pv += tp * vol
            cum_vol += vol

    if cum_vol > 0:
        return cum_pv / cum_vol

    cum_pv_all = 0.0
    cum_vol_all = 0.0
    for c in candles:
        vol = float(c.get("volume") or 0.0)
        if vol > 0:
            tp = (float(c["high"]) + float(c["low"]) + float(c["close"])) / 3.0
            cum_pv_all += tp * vol
            cum_vol_all += vol

    return (cum_pv_all / cum_vol_all) if cum_vol_all > 0 else None


def _evaluate_index_trend(
    candles: List[Dict[str, Any]],
) -> Tuple[str, Optional[float], Optional[float], Optional[float]]:
    if not candles:
        return "SIDEWAYS", None, None, None

    closes = [float(c["close"]) for c in candles]
    last_idx = len(closes) - 1
    index_close = float(closes[last_idx])
    index_ema20 = _calc_ema(closes, 20, last_idx)
    raw_vwap = _calc_session_vwap(candles)
    valid_vwap = raw_vwap if (raw_vwap is not None and raw_vwap > 0) else None
    rounded_vwap = round(valid_vwap, 2) if valid_vwap is not None else None

    if index_ema20 is None:
        return (
            "SIDEWAYS",
            round(index_close, 2),
            None,
            rounded_vwap,
        )

    if valid_vwap is not None:
        if index_close > index_ema20 and index_close > valid_vwap:
            trend = "BULLISH"
        elif index_close < index_ema20 and index_close < valid_vwap:
            trend = "BEARISH"
        else:
            trend = "SIDEWAYS"
    else:
        if index_close > index_ema20:
            trend = "BULLISH"
        elif index_close < index_ema20:
            trend = "BEARISH"
        else:
            trend = "SIDEWAYS"

    return (
        trend,
        round(index_close, 2),
        round(index_ema20, 2),
        rounded_vwap,
    )


def _evaluate_index_aligned_stock(
    meta: Dict[str, Any],
    candles: List[Dict[str, Any]],
    daily_candles: List[Dict[str, Any]],
    effective_side: str,
) -> Optional[Dict[str, Any]]:
    if not candles or len(candles) < 50:
        return None

    closes = [float(c["close"]) for c in candles]
    volumes = [float(c.get("volume") or 0.0) for c in candles]
    last_idx = len(candles) - 1

    close = float(closes[last_idx])
    vol = float(volumes[last_idx])
    ema20 = _calc_ema(closes, 20, last_idx)
    trend_ema = (
        _calc_ema(closes, 200, last_idx)
        if len(candles) >= 200
        else _calc_ema(closes, 50, last_idx)
    )
    rsi14 = _calc_rsi(closes, 14, last_idx)
    vol_sma_20 = _calc_sma(volumes, 20, last_idx)
    vwap = _calc_session_vwap(candles)

    if (
        ema20 is None
        or trend_ema is None
        or rsi14 is None
        or vol_sma_20 is None
        or vol_sma_20 <= 0
        or vwap is None
        or vwap <= 0
    ):
        return None

    vol_ratio = vol / vol_sma_20
    if vol_ratio < 1.5:
        return None

    prev_10_bars = candles[last_idx - 10 : last_idx]
    if len(prev_10_bars) < 10:
        return None
    prev_10_high = max(float(b["high"]) for b in prev_10_bars)
    prev_10_low = min(float(b["low"]) for b in prev_10_bars)

    if effective_side == "BUY":
        matched = (
            close > ema20
            and close > trend_ema
            and close > vwap
            and (55.0 <= rsi14 <= 78.0)
            and vol_ratio >= 1.5
            and close > prev_10_high
        )
    elif effective_side == "SELL":
        matched = (
            close < ema20
            and close < trend_ema
            and close < vwap
            and (22.0 <= rsi14 <= 45.0)
            and vol_ratio >= 1.5
            and close < prev_10_low
        )
    else:
        matched = False

    if not matched:
        return None

    summary = _build_stock_summary(meta, daily_candles, fallback_candles=candles)
    return {
        "symbol": meta["symbol"],
        "name": meta["name"],
        "side": effective_side,
        "ltp": round(close, 2),
        "chg_pct": float(summary.get("chg_pct") or 0.0),
        "volume": int(vol),
        "vol_ratio": round(vol_ratio, 2),
        "rsi": round(rsi14, 2),
        "ema20": round(ema20, 2),
        "vwap": round(vwap, 2),
    }


async def _run_index_aligned_scanner(
    index_symbol: str,
    timeframe: str,
    direction: str,
    limit: int,
    x_upstox_token: Optional[str] = None,
    x_upstox_session: Optional[str] = None,
) -> Dict[str, Any]:
    global _ACTIVE_SCANNER_RUNS

    idx_sym, norm_tf, dir_norm, limit_int = _validate_index_aligned_params(
        index_symbol=index_symbol,
        timeframe=timeframe,
        direction=direction,
        limit=limit,
    )

    effective_tok = resolve_effective_upstox_token(x_upstox_token or x_upstox_session)
    auth_scope = f"LIVE:{_token_fingerprint(effective_tok)}" if effective_tok else "FREE"
    raw_spec = json.dumps(
        {
            "kind": "index_aligned",
            "scope": auth_scope,
            "index_symbol": idx_sym,
            "timeframe": norm_tf,
            "direction": dir_norm,
        },
        sort_keys=True,
        separators=(",", ":"),
    )
    coalesce_key = hashlib.sha256(raw_spec.encode("utf-8")).hexdigest()
    inflight_map = _get_scanner_inflight_map()

    existing_fut = inflight_map.get(coalesce_key)
    if existing_fut is not None and not existing_fut.done():
        try:
            shared_result = await asyncio.wait_for(
                asyncio.shield(existing_fut),
                timeout=SCANNER_RUN_TIMEOUT_SEC + SCANNER_QUEUE_TIMEOUT_SEC + 2.0,
            )
            return _slice_scanner_response(shared_result, limit_int, coalesced=True)
        except asyncio.TimeoutError:
            raise HTTPException(
                status_code=429,
                detail="Scanner is currently busy; please retry shortly",
                headers={"Retry-After": "3"},
            )

    if len(inflight_map) >= _MAX_SCANNER_INFLIGHT:
        raise HTTPException(
            status_code=429,
            detail="Scanner queue is full; please retry shortly",
            headers={"Retry-After": "3"},
        )

    loop = asyncio.get_running_loop()
    leader_fut: asyncio.Future = loop.create_future()
    leader_fut.add_done_callback(_consume_future_exception)
    inflight_map[coalesce_key] = leader_fut

    ctx_reset = _UPSTOX_TOKEN_CTX.set(effective_tok or None)
    try:
        scanner_sem = _get_endpoint_semaphore("scanner_run", SCANNER_MAX_CONCURRENT_RUNS)
        try:
            await asyncio.wait_for(scanner_sem.acquire(), timeout=SCANNER_QUEUE_TIMEOUT_SEC)
        except asyncio.TimeoutError:
            raise HTTPException(
                status_code=429,
                detail="Scanner is currently busy; please retry shortly",
                headers={"Retry-After": "3"},
            )

        try:
            await sync_fno_stocks_from_upstox(force=False)
            index_meta = next(
                (item for item in FNO_INDICES if item["symbol"] == idx_sym),
                resolve_symbol(idx_sym),
            )
            universe = FNO_STOCKS
            scan_start = time.monotonic()
            deadline = scan_start + SCANNER_RUN_TIMEOUT_SEC

            async def _execute_index_aligned(use_free_feed: bool) -> Dict[str, Any]:
                cached_live_fn = (
                    _get_cached_free_candles if use_free_feed else _get_cached_candles
                )
                has_fresh_fn = (
                    _has_fresh_free_scanner_cache
                    if use_free_feed
                    else _has_fresh_scanner_cache
                )
                cached_only_fn = (
                    _get_cached_free_only_candles
                    if use_free_feed
                    else _get_cached_only_candles
                )

                try:
                    index_candles = await cached_live_fn(
                        index_meta, norm_tf, allow_live=True, allow_stale_on_error=True
                    )
                except Exception as exc:
                    if not use_free_feed and _is_auth_error(exc):
                        raise
                    index_candles = cached_only_fn(index_meta, norm_tf)

                index_trend, index_close, index_ema20, index_vwap = _evaluate_index_trend(
                    index_candles
                )

                if dir_norm == "BULLISH":
                    effective_side = "BUY"
                elif dir_norm == "BEARISH":
                    effective_side = "SELL"
                elif index_trend == "BULLISH":
                    effective_side = "BUY"
                elif index_trend == "BEARISH":
                    effective_side = "SELL"
                else:
                    effective_side = "NONE"

                source_label = "FREE_PREVIEW" if use_free_feed else "UPSTOX_LIVE_SCANNER"

                if effective_side == "NONE":
                    vwap_msg = (
                        f"{index_vwap:.2f}"
                        if (index_vwap is not None and index_vwap > 0)
                        else "N/A (Index Vol 0)"
                    )
                    return {
                        "source": source_label,
                        "status": "SIDEWAYS_SKIPPED",
                        "message": (
                            f"{idx_sym} is currently SIDEWAYS on {norm_tf} "
                            f"(Close: {index_close}, EMA20: {index_ema20}, VWAP: {vwap_msg}). "
                            "AUTO momentum scan skipped to avoid choppy trades."
                        ),
                        "index_symbol": idx_sym,
                        "index_trend": index_trend,
                        "direction": dir_norm,
                        "effective_side": "NONE",
                        "timeframe": norm_tf,
                        "index_close": index_close,
                        "index_ema20": index_ema20,
                        "index_vwap": index_vwap,
                        "total_scanned": 0,
                        "universe_size": len(universe),
                        "matched_count": 0,
                        "partial": False,
                        "timed_out_early": False,
                        "rate_limited": False,
                        "elapsed_ms": int((time.monotonic() - scan_start) * 1000),
                        "matches": [],
                    }

                sem = asyncio.Semaphore(SCANNER_CONCURRENCY)
                scanned_symbols: Set[str] = set()
                matches: List[Dict[str, Any]] = []
                rate_limited_mid_scan = False
                timed_out_early = False
                auth_error: Optional[Exception] = None

                async def _scan_stock(meta: Dict[str, Any], live_fetch: bool) -> None:
                    nonlocal rate_limited_mid_scan, auth_error
                    sym = meta["symbol"]
                    if sym in scanned_symbols:
                        return

                    if has_fresh_fn(meta, norm_tf) or not live_fetch:
                        candles = cached_only_fn(meta, norm_tf)
                    else:
                        async with sem:
                            if sym in scanned_symbols:
                                return
                            use_live = (
                                not rate_limited_mid_scan
                                and (deadline - time.monotonic()) > 0.75
                            )
                            if not use_live:
                                candles = cached_only_fn(meta, norm_tf)
                            else:
                                try:
                                    candles = await cached_live_fn(
                                        meta,
                                        norm_tf,
                                        allow_live=True,
                                        allow_stale_on_error=True,
                                    )
                                except Exception as exc:
                                    if not use_free_feed and _is_auth_error(exc):
                                        auth_error = exc
                                        raise
                                    if _is_rate_limit_error(exc):
                                        rate_limited_mid_scan = True
                                    candles = cached_only_fn(meta, norm_tf)

                    if sym not in scanned_symbols:
                        scanned_symbols.add(sym)
                        daily_candles = cached_only_fn(meta, "1D")
                        hit = _evaluate_index_aligned_stock(
                            meta=meta,
                            candles=candles,
                            daily_candles=daily_candles,
                            effective_side=effective_side,
                        )
                        if hit is not None:
                            matches.append(hit)

                for batch_start in range(0, len(universe), SCANNER_BATCH_SIZE):
                    batch = universe[batch_start : batch_start + SCANNER_BATCH_SIZE]
                    remaining = deadline - time.monotonic()
                    if rate_limited_mid_scan or remaining <= 1.0:
                        if remaining <= 1.0:
                            timed_out_early = True
                        for item in universe[batch_start:]:
                            await _scan_stock(item, live_fetch=False)
                        break

                    tasks = [
                        asyncio.create_task(_scan_stock(item, live_fetch=True))
                        for item in batch
                    ]
                    try:
                        await asyncio.wait_for(
                            asyncio.gather(*tasks, return_exceptions=True),
                            timeout=remaining,
                        )
                    except asyncio.TimeoutError:
                        timed_out_early = True
                        for t in tasks:
                            if not t.done():
                                t.cancel()
                        await asyncio.gather(*tasks, return_exceptions=True)
                        for item in universe:
                            if item["symbol"] not in scanned_symbols:
                                await _scan_stock(item, live_fetch=False)
                        break

                    if auth_error is not None:
                        raise auth_error

                matches.sort(
                    key=lambda x: (
                        float(x.get("vol_ratio") or 0.0),
                        abs(float(x.get("chg_pct") or 0.0)),
                    ),
                    reverse=True,
                )
                top_matches = matches[:100]

                return {
                    "source": source_label,
                    "status": "OK",
                    "message": (
                        f"Scanned {len(scanned_symbols)} F&O stocks aligned with "
                        f"{idx_sym} ({index_trend} -> {effective_side}) on {norm_tf}."
                    ),
                    "index_symbol": idx_sym,
                    "index_trend": index_trend,
                    "direction": dir_norm,
                    "effective_side": effective_side,
                    "timeframe": norm_tf,
                    "index_close": index_close,
                    "index_ema20": index_ema20,
                    "index_vwap": index_vwap,
                    "total_scanned": len(scanned_symbols),
                    "universe_size": len(universe),
                    "matched_count": len(top_matches),
                    "partial": bool(timed_out_early or rate_limited_mid_scan),
                    "timed_out_early": timed_out_early,
                    "rate_limited": rate_limited_mid_scan,
                    "elapsed_ms": int((time.monotonic() - scan_start) * 1000),
                    "matches": top_matches,
                }

            _ACTIVE_SCANNER_RUNS += 1
            try:
                if not effective_tok:
                    base_result = await _execute_index_aligned(use_free_feed=True)
                else:
                    try:
                        base_result = await _execute_index_aligned(use_free_feed=False)
                    except Exception as exc:
                        if _is_auth_error(exc):
                            print(
                                "[INDEX_ALIGNED_AUTH_FALLBACK] Upstox unauthorized; switching scan to FREE_PREVIEW"
                            )
                            base_result = await _execute_index_aligned(use_free_feed=True)
                        else:
                            raise
            finally:
                _ACTIVE_SCANNER_RUNS = max(0, _ACTIVE_SCANNER_RUNS - 1)
        finally:
            scanner_sem.release()

        if not leader_fut.done():
            leader_fut.set_result(base_result)
        return _slice_scanner_response(base_result, limit_int, coalesced=False)
    except asyncio.CancelledError:
        if not leader_fut.done():
            leader_fut.set_exception(
                HTTPException(
                    status_code=503,
                    detail="Scanner request interrupted; please retry shortly",
                    headers={"Retry-After": "2"},
                )
            )
        raise
    except Exception as exc:
        if not leader_fut.done():
            leader_fut.set_exception(exc)
        raise
    finally:
        if inflight_map.get(coalesce_key) is leader_fut:
            inflight_map.pop(coalesce_key, None)
        _UPSTOX_TOKEN_CTX.reset(ctx_reset)


@app.get("/api/scanner/index-aligned")
async def get_index_aligned_scanner(
    index_symbol: str = Query("NIFTY"),
    timeframe: str = Query("15m"),
    direction: str = Query("AUTO"),
    limit: str = Query("30"),
    x_upstox_token: Optional[str] = Header(default=None, alias="X-Upstox-Token"),
    x_upstox_session: Optional[str] = Header(default=None, alias="X-Upstox-Session"),
):
    return await _run_index_aligned_scanner(
        index_symbol=index_symbol,
        timeframe=timeframe,
        direction=direction,
        limit=limit,
        x_upstox_token=x_upstox_token,
        x_upstox_session=x_upstox_session,
    )


@app.post("/api/scanner/index-aligned")
async def post_index_aligned_scanner(
    req: Optional[IndexAlignedScannerRequest] = Body(default=None),
    index_symbol: str = Query("NIFTY"),
    timeframe: str = Query("15m"),
    direction: str = Query("AUTO"),
    limit: str = Query("30"),
    x_upstox_token: Optional[str] = Header(default=None, alias="X-Upstox-Token"),
    x_upstox_session: Optional[str] = Header(default=None, alias="X-Upstox-Session"),
):
    eff_index = req.index_symbol if req is not None else index_symbol
    eff_tf = req.timeframe if req is not None else timeframe
    eff_dir = req.direction if req is not None else direction
    eff_limit = req.limit if req is not None else limit
    return await _run_index_aligned_scanner(
        index_symbol=eff_index,
        timeframe=eff_tf,
        direction=eff_dir,
        limit=eff_limit,
        x_upstox_token=x_upstox_token,
        x_upstox_session=x_upstox_session,
    )


# =============================================================================
# LIVE BROKER ORDER EXECUTION (mode: 'live', Idempotency-Key protected)
# =============================================================================

_IDEMPOTENCY_KEY_RE = re.compile(r"^[A-Za-z0-9._-]{8,128}$")
_FO_INSTRUMENT_KEY_RE = re.compile(r"^(?:NSE|BSE)_FO\|[A-Za-z0-9._-]+$")
_LIVE_ORDER_LOCK = threading.Lock()
_LIVE_ORDER_IDEMPOTENCY_TTL_SEC = 24 * 3600.0
_MAX_LIVE_IDEMPOTENCY_KEYS = 5000
_LIVE_ORDER_IDEMPOTENCY: Dict[Tuple[str, str], Dict[str, Any]] = {}
_LIVE_ORDER_HISTORY: Dict[str, Deque[Dict[str, Any]]] = {}


class LiveOrderLeg(BaseModel):
    symbol: str = Field(..., min_length=1, max_length=32)
    expiry: str = Field(..., min_length=4, max_length=32)
    side: str = Field(..., min_length=3, max_length=4)
    type: str = Field(..., min_length=2, max_length=2)
    strike: float = Field(..., gt=0, le=1_000_000)
    lots: int = Field(..., ge=1, le=100)
    price: float = Field(default=0.0, ge=0, le=1_000_000)
    quantity: Optional[int] = Field(default=None, ge=1, le=1_000_000)
    instrument_key: Optional[str] = Field(default=None, max_length=64)


class PlaceLiveOrdersRequest(BaseModel):
    mode: str = Field(..., min_length=1, max_length=16)
    idempotency_key: Optional[str] = Field(default=None, max_length=128)
    order_type: str = Field(default="MARKET", max_length=16)
    product: str = Field(default="I", max_length=4)
    legs: List[LiveOrderLeg] = Field(..., min_length=1, max_length=20)


def _persist_live_order_idempotency(
    token_fp: str,
    idem_key: str,
    status: str,
    response_payload: Optional[Dict[str, Any]] = None,
) -> None:
    try:
        now_wall = time.time()
        resp_json = json.dumps(response_payload) if isinstance(response_payload, dict) else None
        cutoff = now_wall - _LIVE_ORDER_IDEMPOTENCY_TTL_SEC
        with _CANDLE_DB_LOCK:
            conn = _get_candle_db_conn()
            try:
                conn.execute(
                    "DELETE FROM live_order_idempotency WHERE updated_at < ?",
                    (cutoff,),
                )
                conn.execute(
                    """
                    INSERT OR REPLACE INTO live_order_idempotency
                    (token_fp, idem_key, status, updated_at, response_json)
                    VALUES (?, ?, ?, ?, ?)
                    """,
                    (token_fp, idem_key, status, now_wall, resp_json),
                )
                conn.commit()
            finally:
                conn.close()
    except Exception as exc:
        print(f"[LIVE_ORDER_DB_SAVE_IDEM_ERR] err_type={type(exc).__name__}")


def _delete_live_order_idempotency(token_fp: str, idem_key: str) -> None:
    try:
        with _CANDLE_DB_LOCK:
            conn = _get_candle_db_conn()
            try:
                conn.execute(
                    "DELETE FROM live_order_idempotency WHERE token_fp = ? AND idem_key = ?",
                    (token_fp, idem_key),
                )
                conn.commit()
            finally:
                conn.close()
    except Exception as exc:
        print(f"[LIVE_ORDER_DB_DEL_IDEM_ERR] err_type={type(exc).__name__}")


def _persist_live_order_history_batch(
    token_fp: str,
    idem_key: str,
    records: List[Dict[str, Any]],
) -> None:
    if not records:
        return
    try:
        now_wall = time.time()
        rows = [
            (token_fp, idem_key, now_wall, json.dumps({**item, "idempotency_key": idem_key}))
            for item in reversed(records)
        ]
        with _CANDLE_DB_LOCK:
            conn = _get_candle_db_conn()
            try:
                conn.executemany(
                    """
                    INSERT INTO live_order_history (token_fp, idem_key, created_at, record_json)
                    VALUES (?, ?, ?, ?)
                    """,
                    rows,
                )
                conn.execute(
                    """
                    DELETE FROM live_order_history
                    WHERE token_fp = ? AND id NOT IN (
                        SELECT id FROM live_order_history
                        WHERE token_fp = ?
                        ORDER BY id DESC
                        LIMIT 500
                    )
                    """,
                    (token_fp, token_fp),
                )
                conn.commit()
            finally:
                conn.close()
    except Exception as exc:
        print(f"[LIVE_ORDER_DB_SAVE_HIST_ERR] err_type={type(exc).__name__}")


def _load_live_order_state_from_db() -> None:
    try:
        now_wall = time.time()
        now_mono = time.monotonic()
        cutoff = now_wall - _LIVE_ORDER_IDEMPOTENCY_TTL_SEC
        with _CANDLE_DB_LOCK:
            conn = _get_candle_db_conn()
            try:
                conn.execute(
                    "DELETE FROM live_order_idempotency WHERE updated_at < ? OR status = 'IN_FLIGHT'",
                    (cutoff,),
                )
                idem_rows = conn.execute(
                    """
                    SELECT token_fp, idem_key, status, updated_at, response_json
                    FROM live_order_idempotency
                    ORDER BY updated_at ASC
                    LIMIT ?
                    """,
                    (_MAX_LIVE_IDEMPOTENCY_KEYS,),
                ).fetchall()
                hist_fps = conn.execute(
                    "SELECT DISTINCT token_fp FROM live_order_history"
                ).fetchall()
                hist_map: Dict[str, Deque[Dict[str, Any]]] = {}
                for (fp,) in hist_fps:
                    rows = conn.execute(
                        """
                        SELECT record_json FROM live_order_history
                        WHERE token_fp = ?
                        ORDER BY id DESC
                        LIMIT 500
                        """,
                        (fp,),
                    ).fetchall()
                    dq: Deque[Dict[str, Any]] = deque(maxlen=500)
                    for (rec_json,) in rows:
                        try:
                            parsed = json.loads(rec_json)
                            if isinstance(parsed, dict):
                                dq.append(parsed)
                        except Exception:
                            continue
                    if dq:
                        hist_map[str(fp)] = dq
                conn.commit()
            finally:
                conn.close()

        loaded_idem: Dict[Tuple[str, str], Dict[str, Any]] = {}
        for fp, idem_key, status, updated_at_wall, resp_json in idem_rows:
            if not resp_json or status != "COMPLETED":
                continue
            try:
                resp_obj = json.loads(resp_json)
            except Exception:
                continue
            if not isinstance(resp_obj, dict):
                continue
            age = max(0.0, now_wall - float(updated_at_wall or now_wall))
            if age >= _LIVE_ORDER_IDEMPOTENCY_TTL_SEC:
                continue
            loaded_idem[(str(fp), str(idem_key))] = {
                "status": "COMPLETED",
                "updated_at": now_mono - age,
                "response": resp_obj,
            }

        with _LIVE_ORDER_LOCK:
            _LIVE_ORDER_IDEMPOTENCY.update(loaded_idem)
            _prune_live_order_idempotency_unlocked(now_mono)
            for fp, dq in hist_map.items():
                _LIVE_ORDER_HISTORY[fp] = dq
    except Exception as exc:
        print(f"[LIVE_ORDER_DB_LOAD_ERR] err_type={type(exc).__name__}")


def _prune_live_order_idempotency_unlocked(now_mono: float) -> None:
    stale_keys = [
        k
        for k, rec in _LIVE_ORDER_IDEMPOTENCY.items()
        if now_mono - float(rec.get("updated_at", 0.0)) >= _LIVE_ORDER_IDEMPOTENCY_TTL_SEC
    ]
    for k in stale_keys:
        _LIVE_ORDER_IDEMPOTENCY.pop(k, None)
    while len(_LIVE_ORDER_IDEMPOTENCY) > _MAX_LIVE_IDEMPOTENCY_KEYS:
        oldest_key = next(iter(_LIVE_ORDER_IDEMPOTENCY))
        _LIVE_ORDER_IDEMPOTENCY.pop(oldest_key, None)


def _normalize_order_expiry_str(raw_expiry: str) -> str:
    clean = str(raw_expiry or "").strip()
    if re.match(r"^\d{4}-\d{2}-\d{2}$", clean):
        return clean
    for fmt in ("%d %b %Y", "%d-%b-%Y", "%d %b", "%d-%b"):
        try:
            dt = datetime.strptime(clean, fmt)
            if dt.year == 1900:
                now_ist = datetime.now(IST)
                dt = dt.replace(year=now_ist.year)
                if dt.date() < now_ist.date() - timedelta(days=7):
                    dt = dt.replace(year=now_ist.year + 1)
            return dt.strftime("%Y-%m-%d")
        except ValueError:
            continue
    return clean


@app.get("/api/orders/live")
async def get_live_orders_history() -> Dict[str, Any]:
    """Return recent live broker orders scoped to the authenticated user's session."""
    _ = get_auth_headers()
    effective_tok = resolve_effective_upstox_token()
    token_fp = _token_fingerprint(effective_tok)
    with _LIVE_ORDER_LOCK:
        records = list(_LIVE_ORDER_HISTORY.get(token_fp) or ())
    return {
        "mode": "live",
        "count": len(records),
        "orders": records,
    }


@app.post("/api/orders/place")
async def place_live_orders(
    req: PlaceLiveOrdersRequest,
    idempotency_key_header: Optional[str] = Header(default=None, alias="Idempotency-Key"),
    x_idempotency_key_header: Optional[str] = Header(default=None, alias="X-Idempotency-Key"),
) -> Dict[str, Any]:
    """Place live F&O orders via Upstox broker API with idempotency protection."""
    auth_headers = get_auth_headers()
    effective_tok = resolve_effective_upstox_token()
    token_fp = _token_fingerprint(effective_tok)

    mode_norm = req.mode.strip().lower()
    if mode_norm != "live":
        raise HTTPException(
            status_code=400,
            detail="Only mode='live' is accepted on /api/orders/place",
        )

    header_key = (idempotency_key_header or x_idempotency_key_header or "").strip()
    body_key = (req.idempotency_key or "").strip()
    if header_key and body_key and header_key != body_key:
        raise HTTPException(
            status_code=400,
            detail="Idempotency-Key header does not match payload idempotency_key",
        )
    idem_key = header_key or body_key
    if not idem_key or not _IDEMPOTENCY_KEY_RE.match(idem_key):
        raise HTTPException(
            status_code=400,
            detail="Valid Idempotency-Key (8-128 alphanumeric, '-', '_', '.') is required",
        )

    order_type_norm = req.order_type.strip().upper()
    if order_type_norm not in ("MARKET", "LIMIT"):
        raise HTTPException(
            status_code=400,
            detail="order_type must be MARKET or LIMIT",
        )

    product_norm = req.product.strip().upper()
    if product_norm not in ("I", "D"):
        raise HTTPException(
            status_code=400,
            detail="product must be 'I' (Intraday) or 'D' (Delivery)",
        )

    validated_legs: List[Dict[str, Any]] = []
    for idx, leg in enumerate(req.legs):
        side_norm = leg.side.strip().upper()
        opt_type_norm = leg.type.strip().upper()
        sym_norm = leg.symbol.strip().upper()
        if side_norm not in ("BUY", "SELL"):
            raise HTTPException(
                status_code=400,
                detail=f"Leg {idx + 1}: side must be BUY or SELL",
            )
        if opt_type_norm not in ("CE", "PE"):
            raise HTTPException(
                status_code=400,
                detail=f"Leg {idx + 1}: type must be CE or PE",
            )
        if order_type_norm == "LIMIT" and float(leg.price) <= 0:
            raise HTTPException(
                status_code=400,
                detail=f"Leg {idx + 1}: positive limit price is required for LIMIT orders",
            )
        explicit_ikey = (leg.instrument_key or "").strip()
        if explicit_ikey and not _FO_INSTRUMENT_KEY_RE.match(explicit_ikey):
            raise HTTPException(
                status_code=400,
                detail=f"Leg {idx + 1}: invalid instrument_key format",
            )
        validated_legs.append(
            {
                "symbol": sym_norm,
                "expiry": _normalize_order_expiry_str(leg.expiry),
                "raw_expiry": leg.expiry.strip(),
                "side": side_norm,
                "type": opt_type_norm,
                "strike": float(leg.strike),
                "lots": int(leg.lots),
                "price": float(leg.price),
                "quantity": int(leg.quantity) if leg.quantity else None,
                "instrument_key": explicit_ikey or None,
            }
        )

    idem_cache_key = (token_fp, idem_key)
    now_mono = time.monotonic()
    with _LIVE_ORDER_LOCK:
        _prune_live_order_idempotency_unlocked(now_mono)
        existing = _LIVE_ORDER_IDEMPOTENCY.get(idem_cache_key)
        if existing:
            if existing.get("status") == "IN_FLIGHT":
                raise HTTPException(
                    status_code=409,
                    detail="An identical live order request is already being processed",
                )
            cached_resp = existing.get("response")
            if isinstance(cached_resp, dict):
                return {**cached_resp, "idempotent_replay": True}
        _LIVE_ORDER_IDEMPOTENCY[idem_cache_key] = {
            "status": "IN_FLIGHT",
            "updated_at": now_mono,
        }
    await asyncio.to_thread(_persist_live_order_idempotency, token_fp, idem_key, "IN_FLIGHT")

    try:
        client = await get_http_client()
        contracts_cache: Dict[Tuple[str, str], List[Dict[str, Any]]] = {}
        results: List[Dict[str, Any]] = []
        placed_count = 0
        failed_count = 0
        timestamp_ist = datetime.now(IST).strftime("%H:%M:%S")
        broker_headers = {
            **auth_headers,
            "Content-Type": "application/json",
            "Accept": "application/json",
        }

        for idx, leg in enumerate(validated_legs):
            sym_meta = resolve_symbol(leg["symbol"])
            lot_size = int(sym_meta.get("lot_size") or 1)
            instrument_token = leg["instrument_key"]
            resolved_expiry = leg["expiry"]

            if not instrument_token:
                cache_pair = (leg["symbol"], leg["expiry"])
                try:
                    if cache_pair not in contracts_cache:
                        chosen_exp, _, exp_contracts = await resolve_symbol_expiries(
                            client,
                            sym_meta["instrument_key"],
                            leg["expiry"],
                        )
                        contracts_cache[cache_pair] = exp_contracts
                        resolved_expiry = chosen_exp
                    else:
                        exp_contracts = contracts_cache[cache_pair]
                        if exp_contracts and exp_contracts[0].get("expiry"):
                            resolved_expiry = str(exp_contracts[0].get("expiry"))
                    matched_contract = next(
                        (
                            c
                            for c in exp_contracts
                            if str(c.get("instrument_type", "")).upper() == leg["type"]
                            and abs(float(c.get("strike_price") or 0.0) - leg["strike"]) < 0.05
                        ),
                        None,
                    )
                    if matched_contract:
                        instrument_token = str(matched_contract.get("instrument_key") or "").strip()
                        c_lot = int(matched_contract.get("lot_size") or 0)
                        if c_lot > 0:
                            lot_size = c_lot
                except HTTPException as lookup_exc:
                    failed_count += 1
                    results.append(
                        {
                            "index": idx,
                            "mode": "live",
                            "symbol": leg["symbol"],
                            "expiry": leg["raw_expiry"],
                            "side": leg["side"],
                            "type": leg["type"],
                            "strike": leg["strike"],
                            "lots": leg["lots"],
                            "quantity": leg["lots"] * max(1, lot_size),
                            "price": leg["price"],
                            "status": "FAILED",
                            "broker_order_id": None,
                            "error_message": _redact_sensitive_text(lookup_exc.detail)[:200],
                            "timestamp": timestamp_ist,
                        }
                    )
                    continue

            if not instrument_token:
                failed_count += 1
                results.append(
                    {
                        "index": idx,
                        "mode": "live",
                        "symbol": leg["symbol"],
                        "expiry": resolved_expiry,
                        "side": leg["side"],
                        "type": leg["type"],
                        "strike": leg["strike"],
                        "lots": leg["lots"],
                        "quantity": leg["lots"] * max(1, lot_size),
                        "price": leg["price"],
                        "status": "FAILED",
                        "broker_order_id": None,
                        "error_message": "Matching option contract not found on broker",
                        "timestamp": timestamp_ist,
                    }
                )
                continue

            quantity = int(leg["quantity"]) if leg["quantity"] else int(leg["lots"]) * max(1, lot_size)
            if quantity <= 0 or quantity > 1_000_000:
                failed_count += 1
                results.append(
                    {
                        "index": idx,
                        "mode": "live",
                        "symbol": leg["symbol"],
                        "expiry": resolved_expiry,
                        "side": leg["side"],
                        "type": leg["type"],
                        "strike": leg["strike"],
                        "lots": leg["lots"],
                        "quantity": quantity,
                        "price": leg["price"],
                        "status": "FAILED",
                        "broker_order_id": None,
                        "error_message": "Invalid order quantity",
                        "timestamp": timestamp_ist,
                    }
                )
                continue

            broker_payload = {
                "quantity": quantity,
                "product": product_norm,
                "validity": "DAY",
                "price": round(float(leg["price"]), 2) if order_type_norm == "LIMIT" else 0,
                "tag": "oc_live",
                "instrument_token": instrument_token,
                "order_type": order_type_norm,
                "transaction_type": leg["side"],
                "disclosed_quantity": 0,
                "trigger_price": 0,
                "is_amo": False,
            }

            try:
                broker_resp = await client.post(
                    f"{UPSTOX_BASE_URL}/order/place",
                    headers=broker_headers,
                    json=broker_payload,
                    timeout=12.0,
                )
                resp_json: Dict[str, Any] = {}
                try:
                    parsed = broker_resp.json()
                    if isinstance(parsed, dict):
                        resp_json = parsed
                except Exception:
                    resp_json = {}

                if 200 <= broker_resp.status_code < 300 and str(resp_json.get("status", "")).lower() != "error":
                    data_obj = resp_json.get("data") if isinstance(resp_json.get("data"), dict) else {}
                    broker_order_id = str(data_obj.get("order_id") or "").strip() or None
                    placed_count += 1
                    results.append(
                        {
                            "index": idx,
                            "mode": "live",
                            "symbol": leg["symbol"],
                            "expiry": resolved_expiry,
                            "side": leg["side"],
                            "type": leg["type"],
                            "strike": leg["strike"],
                            "lots": leg["lots"],
                            "quantity": quantity,
                            "price": leg["price"],
                            "status": "EXECUTED" if order_type_norm == "MARKET" else "OPEN",
                            "broker_order_id": broker_order_id,
                            "error_message": None,
                            "timestamp": timestamp_ist,
                        }
                    )
                else:
                    err_list = resp_json.get("errors")
                    raw_msg = ""
                    if isinstance(err_list, list) and err_list:
                        first_err = err_list[0]
                        if isinstance(first_err, dict):
                            raw_msg = str(first_err.get("message") or first_err.get("errorCode") or "")
                    if not raw_msg:
                        raw_msg = str(resp_json.get("message") or f"Broker returned HTTP {broker_resp.status_code}")
                    failed_count += 1
                    results.append(
                        {
                            "index": idx,
                            "mode": "live",
                            "symbol": leg["symbol"],
                            "expiry": resolved_expiry,
                            "side": leg["side"],
                            "type": leg["type"],
                            "strike": leg["strike"],
                            "lots": leg["lots"],
                            "quantity": quantity,
                            "price": leg["price"],
                            "status": "REJECTED",
                            "broker_order_id": None,
                            "error_message": _redact_sensitive_text(raw_msg)[:220],
                            "timestamp": timestamp_ist,
                        }
                    )
            except httpx.TimeoutException:
                failed_count += 1
                results.append(
                    {
                        "index": idx,
                        "mode": "live",
                        "symbol": leg["symbol"],
                        "expiry": resolved_expiry,
                        "side": leg["side"],
                        "type": leg["type"],
                        "strike": leg["strike"],
                        "lots": leg["lots"],
                        "quantity": quantity,
                        "price": leg["price"],
                        "status": "FAILED",
                        "broker_order_id": None,
                        "error_message": "Broker order request timed out. Check broker order book before retrying.",
                        "timestamp": timestamp_ist,
                    }
                )
            except Exception as exc:
                print(f"[LIVE_ORDER_ERR] idx={idx} err_type={type(exc).__name__}")
                failed_count += 1
                results.append(
                    {
                        "index": idx,
                        "mode": "live",
                        "symbol": leg["symbol"],
                        "expiry": resolved_expiry,
                        "side": leg["side"],
                        "type": leg["type"],
                        "strike": leg["strike"],
                        "lots": leg["lots"],
                        "quantity": quantity,
                        "price": leg["price"],
                        "status": "FAILED",
                        "broker_order_id": None,
                        "error_message": "Unable to reach broker order endpoint",
                        "timestamp": timestamp_ist,
                    }
                )

        response_payload: Dict[str, Any] = {
            "mode": "live",
            "idempotency_key": idem_key,
            "idempotent_replay": False,
            "order_type": order_type_norm,
            "product": product_norm,
            "placed_count": placed_count,
            "failed_count": failed_count,
            "results": results,
        }

        with _LIVE_ORDER_LOCK:
            _LIVE_ORDER_IDEMPOTENCY[idem_cache_key] = {
                "status": "COMPLETED",
                "updated_at": time.monotonic(),
                "response": response_payload,
            }
            history_dq = _LIVE_ORDER_HISTORY.setdefault(token_fp, deque(maxlen=500))
            for item in reversed(results):
                history_dq.appendleft({**item, "idempotency_key": idem_key})
        await asyncio.to_thread(
            _persist_live_order_idempotency,
            token_fp,
            idem_key,
            "COMPLETED",
            response_payload,
        )
        await asyncio.to_thread(
            _persist_live_order_history_batch,
            token_fp,
            idem_key,
            results,
        )

        return response_payload
    except HTTPException:
        removed_in_flight = False
        with _LIVE_ORDER_LOCK:
            rec = _LIVE_ORDER_IDEMPOTENCY.get(idem_cache_key)
            if rec and rec.get("status") == "IN_FLIGHT":
                _LIVE_ORDER_IDEMPOTENCY.pop(idem_cache_key, None)
                removed_in_flight = True
        if removed_in_flight:
            await asyncio.to_thread(_delete_live_order_idempotency, token_fp, idem_key)
        raise
    except Exception:
        removed_in_flight = False
        with _LIVE_ORDER_LOCK:
            rec = _LIVE_ORDER_IDEMPOTENCY.get(idem_cache_key)
            if rec and rec.get("status") == "IN_FLIGHT":
                _LIVE_ORDER_IDEMPOTENCY.pop(idem_cache_key, None)
                removed_in_flight = True
        if removed_in_flight:
            await asyncio.to_thread(_delete_live_order_idempotency, token_fp, idem_key)
        raise
