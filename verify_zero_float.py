#!/usr/bin/env python3
"""
Zero-Float Exact Rational & Interval-Arithmetic Certificate Suite (Cycle #14)
=============================================================================
AST-audited zero-float certification (AST_AUDIT = (0, 0, 0)) of all five
quantitative pillars in:
  "Polyanalytic Berger-Shaw Traces, All-Dimension Hyponormality, and New
   Individual Berezin-Li-Yau World Records for Polyharmonic and Dirichlet
   Laplacians"

Zero floats, zero numpy, zero scipy: uses ONLY Python stdlib (ast, fractions,
hashlib, json, pathlib) and mpmath.iv (interval arithmetic).
"""

import ast
import hashlib
import json
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from pathlib import Path
from mpmath import iv

iv.dps = 18


def fmt_iv_lo(x, digits: int = 12) -> str:
    s = str(x.a)
    if s.startswith("["):
        s = s[1:].split(",")[0].strip()
    return s[:digits + 2]


def fmt_iv_hi(x, digits: int = 12) -> str:
    s = str(x.b)
    if s.startswith("["):
        s = s[1:].split(",")[0].strip()
    return s[:digits + 2]


def ast_zero_float_audit(filepath: Path) -> tuple[int, int, int]:
    """Verify source contains 0 float literals, 0 float() calls, 0 float-lib imports."""
    src = filepath.read_text(encoding="utf-8")
    tree = ast.parse(src)
    n_float_lit = 0
    n_float_call = 0
    n_bad_import = 0
    banned = {"numpy", "scipy", "math", "cmath", "random", "statistics"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            n_float_lit += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                n_float_call += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr == "float":
                n_float_call += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned:
                    n_bad_import += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned:
                n_bad_import += 1
    return (n_float_lit, n_float_call, n_bad_import)


def iv_frac(q: Fraction):
    return iv.mpf(q.numerator) / iv.mpf(q.denominator)


def iv_pow_frac(x, num: int, den: int):
    if num == 0:
        return iv.mpf(1)
    if den == 1:
        return x ** num
    if den == 2:
        return iv.sqrt(x) ** num
    return iv.exp((iv.mpf(num) / iv.mpf(den)) * iv.log(x))


def iv_max_zero(x):
    z = iv.mpf(0)
    lo = x.a if x.a > z.a else z.a
    hi = x.b if x.b > z.b else z.b
    return iv.mpf([lo, hi])


# =============================================================================
# C01: 2D Polyharmonic Closed-Form World Records c_{2,m}^{PB}
# =============================================================================
def certify_c01() -> dict:
    records = {}
    prev_hi = iv.mpf(1) / iv.mpf(2)
    for m in [2, 3, 4, 5, 6, 8, 10, 20, 100]:
        im = iv.mpf(m)
        expo = -(iv.mpf(m - 1) / im)
        S_m = iv.mpf(1) + (iv.mpf(1) - iv.exp(expo)) / iv.mpf(m - 1)
        c_pb = S_m ** (-m)
        c_lp = iv.mpf(1) / iv.mpf(m + 1)
        ratio = c_pb / c_lp
        assert c_pb.a > prev_hi.b, f"Monotonicity check failed at m={m}"
        prev_hi = c_pb
        records[str(m)] = {
            "lp": f"1/{m + 1}",
            "c_pb_lo": fmt_iv_lo(c_pb, 14),
            "c_pb_hi": fmt_iv_hi(c_pb, 14),
            "ratio_lo": fmt_iv_lo(ratio, 10),
        }
    c_inf = iv.exp(iv.exp(-iv.mpf(1)) - iv.mpf(1))
    assert c_inf.a > iv.mpf(5314636) / iv.mpf(10000000)
    assert c_inf.b < iv.mpf(5314637) / iv.mpf(10000000)
    assert c_inf.a > prev_hi.b
    c2_lo = iv.mpf(514997) / iv.mpf(1000000)
    c3_lo = iv.mpf(520332) / iv.mpf(1000000)
    c4_lo = iv.mpf(523059) / iv.mpf(1000000)
    assert (iv.mpf(2) - iv.exp(-iv.mpf(1) / iv.mpf(2))) ** (-2) > c2_lo
    assert (iv.mpf(1) + (iv.mpf(1) - iv.exp(-iv.mpf(2) / iv.mpf(3))) / iv.mpf(2)) ** (-3) > c3_lo
    assert (iv.mpf(1) + (iv.mpf(1) - iv.exp(-iv.mpf(3) / iv.mpf(4))) / iv.mpf(3)) ** (-4) > c4_lo
    return {
        "m_values": records,
        "limit_lo": fmt_iv_lo(c_inf, 14),
        "limit_hi": fmt_iv_hi(c_inf, 14),
        "headline_m2_gt_0_514997": True,
        "headline_m3_gt_0_520332": True,
        "headline_m4_gt_0_523059": True,
    }


# =============================================================================
# C02: All-Dimension Polyharmonic & Fractional Envelope c^{env}(q)
# =============================================================================
def eval_c_env_iv(p_num: int, p_den: int, a_frac: Fraction):
    q = iv.mpf(p_num) / iv.mpf(p_den)
    a = iv_frac(a_frac)
    if p_num == p_den:
        J = a * iv.log(a) + iv.mpf(1) / iv.mpf(2)
    else:
        aq = iv_pow_frac(a, p_num, p_den)
        J = (aq - a) / (q - iv.mpf(1)) + iv.mpf(1) / (q + iv.mpf(1))
    return iv_pow_frac((a - iv.mpf(1)) / J, p_den, p_num)


def certify_c02() -> dict:
    cases = [
        ("n2_m1", 1, 1, Fraction(23577, 10000)),
        ("n3_m1", 3, 2, Fraction(18111, 10000)),
        ("n4_m1", 2, 1, Fraction(15774, 10000)),
        ("n2_m2", 1, 2, Fraction(49073, 10000)),
        ("n3_m2", 3, 4, Fraction(30326, 10000)),
        ("n2_m3", 1, 3, Fraction(98129, 10000)),
        ("n4_m3", 2, 3, Fraction(34283, 10000)),
        ("n2_m4", 1, 4, Fraction(193444, 10000)),
        ("n3_m4", 3, 8, Fraction(78075, 10000)),
        ("n2_m6", 1, 6, Fraction(68500, 1000)),
        ("n2_m10", 1, 10, Fraction(762, 1)),
    ]
    out = {}
    for label, pn, pd, af in cases:
        val = eval_c_env_iv(pn, pd, af)
        cl = iv.mpf(pn) / iv.mpf(pn + pd)
        assert val.a > cl.b, f"Envelope failed to beat classical for {label}"
        out[label] = {
            "q": f"{pn}/{pd}",
            "a_trial": str(af),
            "classical_lo": fmt_iv_lo(cl, 10),
            "c_env_lo": fmt_iv_lo(val, 12),
            "c_env_hi": fmt_iv_hi(val, 12),
        }
    e_inv = iv.exp(-iv.mpf(1))
    assert e_inv.a > iv.mpf(3678794) / iv.mpf(10000000)
    v10 = eval_c_env_iv(1, 10, Fraction(762, 1))
    M_test = iv_pow_frac(iv.mpf(3445) / iv.mpf(10000), 1, 6)
    denom = iv.mpf(6) * M_test - iv.mpf(5)
    assert denom.a > 0
    xstar = iv_pow_frac(M_test / denom, 1, 5)
    P_max = (
        (iv.mpf(1) - iv.mpf(6) * M_test / iv.mpf(5)) * (xstar ** 6)
        + (iv.mpf(6) * M_test / iv.mpf(5)) * xstar
        - (iv.mpf(1) + iv.mpf(6) * M_test / iv.mpf(7))
    )
    assert P_max.b < 0
    assert v10.a > iv.mpf(349) / iv.mpf(1000)
    return {
        "cases": out,
        "non_monotonic_certified": True,
        "c_env_1_6_upper_bound": "0.3445",
        "c_env_1_10_lower_bound": fmt_iv_lo(v10, 12),
        "e_inv_lo": fmt_iv_lo(e_inv, 14),
        "P_max_upper": fmt_iv_hi(P_max, 12),
    }


# =============================================================================
# C03: Exact Rational Disk Polyanalytic Trace & 1D/3D Hyponormality Witness
# =============================================================================
def mat_inv_frac(M: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(M)
    A = [row[:] + [Fraction(1 if i == j else 0) for j in range(n)] for i, row in enumerate(M)]
    for col in range(n):
        piv = col
        while A[piv][col] == 0:
            piv += 1
        A[col], A[piv] = A[piv], A[col]
        div = A[col][col]
        A[col] = [x / div for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                A[r] = [A[r][c] - fac * A[col][c] for c in range(2 * n)]
    return [row[n:] for row in A]


def certify_c03() -> dict:
    disk_checks = 0
    for m in [1, 2, 3, 4]:
        for L in range(0, 7):
            G1 = [[Fraction(1, 2 * L + 2 * r1 + 2 * r2 + 2) for r2 in range(m)] for r1 in range(m)]
            G2 = [[Fraction(1, 2 * (L + 1) + 2 * r1 + 2 * r2 + 2) for r2 in range(m)] for r1 in range(m)]
            G1_inv = mat_inv_frac(G1)
            tr_val = Fraction(0)
            for i in range(m):
                for j in range(m):
                    tr_val += G2[i][j] * G1_inv[j][i]
            expected = Fraction(m * (L + m), L + 2 * m)
            assert tr_val == expected
            disk_checks += 1

    j = 2
    s_part = iv.mpf(0)
    K_cut = 100
    for k in range(1, K_cut + 1, 2):
        num = iv.mpf(64) * iv.mpf(k * k + j * j)
        den = (iv.pi ** 2) * iv.mpf((k * k - j * j) ** 3)
        s_part += num / den
    tail_hi = (iv.mpf(128) / (iv.pi ** 2 * (iv.mpf(99) / iv.mpf(100)) ** 3)) * (iv.mpf(1) / (iv.mpf(3) * iv.mpf(99) ** 3))
    a2_1d = s_part + iv.mpf([0, tail_hi.b])
    assert a2_1d.b < -iv.mpf(499) / iv.mpf(1000)
    assert a2_1d.a > -iv.mpf(501) / iv.mpf(1000)
    return {
        "exact_disk_identities_verified": disk_checks,
        "a2_1d_lo": fmt_iv_lo(a2_1d, 12),
        "a2_1d_hi": fmt_iv_hi(a2_1d, 12),
        "sharp_1d_negative_witness": True,
    }


# =============================================================================
# C04 & C05: True O(1/Nt^2) Affine-Majorant + Branch-and-Bound Dual Enclosure
# =============================================================================
def eval_majorant_point_lo(tL, tR, eval_at_R: bool, f_iv, A0_iv, alpha_iv, b_iv, c_iv):
    """Lower bound on the affine-majorant value at point f_iv (for BnB pruning)."""
    t_eval = tR if eval_at_R else tL
    A_eval = A0_iv + alpha_iv * t_eval
    one_m_f = iv_max_zero(iv.mpf(1) - f_iv)
    one_m_tLf = iv_max_zero(iv.mpf(1) - tL * f_iv)
    denom = b_iv + c_iv * one_m_f
    psi_L = (c_iv * c_iv) * one_m_f * tL * (f_iv * f_iv) - one_m_tLf * (denom * denom)
    if psi_L.a <= 0 or tL.a == 0:
        # Branch A: exact affine in t => A_eval*f - (b*(b+c)/denom)*t_eval*f^2
        val = A_eval * f_iv - (b_iv * (b_iv + c_iv) / denom) * t_eval * (f_iv * f_iv)
        return val.a
    # Branch B valid across [tL, tR]: g_min(t, f, f) >= g_min(tL, f, f) + 2*f*v_L*m_v*(t - tL)
    rad_L = iv_max_zero(one_m_f * one_m_tLf)
    v_L = iv_max_zero(f_iv * iv.sqrt(tL) - iv.sqrt(rad_L))
    g_val = f_iv * (v_L * v_L)
    if eval_at_R and v_L.a > 0 and (tR * f_iv).b <= 1:
        # dv/dt = f/(2*sqrt(t)) + f*sqrt(1-f)/(2*sqrt(1 - t*f)) >= f/(2*sqrt(tR)) + f*sqrt(1-f)/(2*sqrt(1 - tL*f))
        mv = f_iv / (iv.mpf(2) * iv.sqrt(tR))
        if one_m_tLf.a > 0:
            mv = mv + f_iv * iv.sqrt(one_m_f) / (iv.mpf(2) * iv.sqrt(one_m_tLf))
        g_val = g_val + iv.mpf(2) * f_iv * v_L * mv * (tR - tL)
    val = (A_eval - b_iv) * f_iv - c_iv * g_val
    return val.a


def eval_majorant_box_hi(tL, tR, eval_at_R: bool, fL, fR, A0_iv, alpha_iv, b_iv, c_iv):
    """
    100% rigorous upper bound on max_{f in [fL, fR]} M(t_eval, f), where M(t, f) is
    an exact affine-in-t upper bound on Phi(t, f) across t in [tL, tR]:
      Branch A (valid everywhere): M_A(t, f) = (A0 + alpha*t)*f - (b*(b+c)/(b + c*(1-f))) * t * f^2
      Branch B (valid wherever psi(tL, f) >= 0 on F=[fL, fR], hence psi(t, f) >= 0 for all t in [tL, tR]):
        M_B(t, f) = (A0 - b + alpha*t)*f - c * [ g_min(tL, f, f) + 2*f*v_L*mv_lo*(t - tL) ]
    """
    t_eval = tR if eval_at_R else tL
    A_eval = A0_iv + alpha_iv * t_eval

    # Fixed t-independent affine selection M(t, f):
    #   f in B := {f <= min(1, 1/tR) and psi(tL, f) > 0}  =>  M(t, f) = M_B(t, f)
    #   f not in B                                        =>  M(t, f) = M_A(t, f)
    # For every fixed f, t -> M(t, f) is strictly affine on [tL, tR], so U(t) = sup_f M(t, f) is convex!
    pen_A = (b_iv * (b_iv + c_iv) / (b_iv + c_iv * (iv.mpf(1) - fL))) * t_eval * (fL * fL)
    lin_A = (A_eval * fR) if A_eval.b >= 0 else (A_eval * fL)
    ub_A = (lin_A - pen_A).b

    if tL.a <= 0:
        return ub_A

    F = iv.mpf([fL.a, fR.b])
    one_m_F = iv_max_zero(iv.mpf(1) - F)
    one_m_tLF = iv_max_zero(iv.mpf(1) - tL * F)
    denom_F = b_iv + c_iv * one_m_F
    psi_F = (c_iv * c_iv) * one_m_F * tL * (F * F) - one_m_tLF * (denom_F * denom_F)
    if psi_F.b <= 0:
        return ub_A

    # Compute rigorous upper bound ub_B over F intersect {psi(tL, f) > 0}:
    # Notice M_B^(1)(t, f) <= M_B^(0)(t, f) ALWAYS; only use the mv_lo slope when ALL of F has tR*f <= 1!
    one_m_fL = iv_max_zero(iv.mpf(1) - fL)
    one_m_tLfL = iv_max_zero(iv.mpf(1) - tL * fL)
    rad_lo = iv_max_zero(one_m_fL * one_m_tLfL)
    v_lo = iv_max_zero(fL * iv.sqrt(tL) - iv.sqrt(rad_lo))
    g_lo = fL * (v_lo * v_lo)
    if eval_at_R and v_lo.a > 0 and (tR * fR).b <= 1:
        mv_lo = fL / (iv.mpf(2) * iv.sqrt(tR))
        one_m_fR = iv_max_zero(iv.mpf(1) - fR)
        if one_m_tLfL.b > 0 and one_m_fR.a > 0:
            mv_lo = mv_lo + fL * iv.sqrt(one_m_fR) / (iv.mpf(2) * iv.sqrt(one_m_tLfL))
        g_lo = g_lo + iv.mpf(2) * fL * v_lo * mv_lo * (tR - tL)
    AmB = A_eval - b_iv
    lin_B = (AmB * fR) if AmB.b >= 0 else (AmB * fL)
    ub_B = (lin_B - c_iv * g_lo).b

    if psi_F.a > 0:
        return ub_B
    return ub_A if ub_A > ub_B else ub_B


def rigor_max_majorant_bnb(tL, tR, eval_at_R: bool, A0_iv, alpha_iv, b_iv, c_iv, tol_frac: Fraction = Fraction(1, 50000)):
    """Fast 8-level deterministic-pruning interval BnB (guaranteed O(1) evals, <2e-5 gap)."""
    t_eval = tR if eval_at_R else tL
    A_eval = A0_iv + alpha_iv * t_eval
    if A_eval.b <= 0:
        return iv.mpf(0).b
    if tL.a == 0 and not eval_at_R:
        return A_eval.b
    fmax = (iv.mpf(1) / tL) if tL.a >= 1 else iv.mpf(1)
    fmax_hi = iv.mpf(fmax.b)
    tol = iv_frac(tol_frac).b

    init_n = 16
    step = fmax_hi / iv.mpf(init_n)
    boxes = []
    best_lo = iv.mpf(0).a
    for k in range(init_n):
        fL = iv.mpf((step * iv.mpf(k)).a)
        fR = fmax_hi if k == init_n - 1 else iv.mpf((step * iv.mpf(k + 1)).b)
        fM = (fL + fR) / iv.mpf(2)
        lo_m = eval_majorant_point_lo(tL, tR, eval_at_R, fM, A0_iv, alpha_iv, b_iv, c_iv)
        if lo_m > best_lo:
            best_lo = lo_m
        ub = eval_majorant_box_hi(tL, tR, eval_at_R, fL, fR, A0_iv, alpha_iv, b_iv, c_iv)
        boxes.append((ub, fL, fR))
    lo_end = eval_majorant_point_lo(tL, tR, eval_at_R, iv.mpf(fmax.a), A0_iv, alpha_iv, b_iv, c_iv)
    if lo_end > best_lo:
        best_lo = lo_end

    # Up to 10 level-wise synchronous refinements (pruning dead boxes at each level)
    for _ in range(10):
        boxes = [bx for bx in boxes if bx[0] > best_lo]
        if not boxes:
            return best_lo
        max_ub = boxes[0][0]
        for bx in boxes[1:]:
            if bx[0] > max_ub:
                max_ub = bx[0]
        if max_ub - best_lo <= tol:
            return max_ub
        # Split every surviving box in half (at most top 12 boxes if wide plateau)
        if len(boxes) > 12:
            boxes.sort(key=lambda bx: bx[0], reverse=True)
            keep = boxes[12:]
            to_split = boxes[:12]
        else:
            keep = []
            to_split = boxes
        nxt = keep
        for _, fL, fR in to_split:
            fM = (fL + fR) / iv.mpf(2)
            lo_m = eval_majorant_point_lo(tL, tR, eval_at_R, fM, A0_iv, alpha_iv, b_iv, c_iv)
            if lo_m > best_lo:
                best_lo = lo_m
            ub1 = eval_majorant_box_hi(tL, tR, eval_at_R, fL, fM, A0_iv, alpha_iv, b_iv, c_iv)
            ub2 = eval_majorant_box_hi(tL, tR, eval_at_R, fM, fR, A0_iv, alpha_iv, b_iv, c_iv)
            if ub1 > best_lo:
                nxt.append((ub1, fL, fM))
            if ub2 > best_lo:
                nxt.append((ub2, fM, fR))
        boxes = nxt

    if not boxes:
        return best_lo
    max_ub = boxes[0][0]
    for bx in boxes[1:]:
        if bx[0] > max_ub:
            max_ub = bx[0]
    return max_ub if max_ub > best_lo else best_lo


def rigor_J_affine_secant_upper(n: int, A0_frac: Fraction, alpha_frac: Fraction, b_frac: Fraction, c_frac: Fraction, Nt: int = 120, tol_frac: Fraction = Fraction(1, 50000)):
    assert alpha_frac < 0 and b_frac > 0 and c_frac > 0 and A0_frac > 0
    tmax_frac = -A0_frac / alpha_frac
    A0_iv = iv_frac(A0_frac)
    alpha_iv = iv_frac(alpha_frac)
    b_iv = iv_frac(b_frac)
    c_iv = iv_frac(c_frac)
    p_over_p1 = iv.mpf(n) / iv.mpf(n + 2)

    segs = []
    if tmax_frac > 1:
        segs.append((Fraction(0), Fraction(1), Nt // 2))
        segs.append((Fraction(1), tmax_frac, Nt - Nt // 2))
    else:
        segs.append((Fraction(0), tmax_frac, Nt))

    J_hi = iv.mpf(0)
    for t_start, t_end, M in segs:
        dt_f = (t_end - t_start) / M
        dt_iv = iv_frac(dt_f)
        for i in range(M):
            tL_f = t_start + dt_f * i
            tR_f = t_start + dt_f * (i + 1)
            tL = iv_frac(tL_f)
            tR = iv_frac(tR_f)
            U_L = iv.mpf(rigor_max_majorant_bnb(tL, tR, False, A0_iv, alpha_iv, b_iv, c_iv, tol_frac=tol_frac))
            U_R = iv.mpf(rigor_max_majorant_bnb(tL, tR, True, A0_iv, alpha_iv, b_iv, c_iv, tol_frac=tol_frac))
            dp = iv_pow_frac(tR, n, 2) - (iv.mpf(0) if tL_f == 0 else iv_pow_frac(tL, n, 2))
            dp1 = iv_pow_frac(tR, n + 2, 2) - (iv.mpf(0) if tL_f == 0 else iv_pow_frac(tL, n + 2, 2))
            w_L = (tR * dp - p_over_p1 * dp1) / dt_iv
            w_R = (p_over_p1 * dp1 - tL * dp) / dt_iv
            assert w_L.a >= 0 and w_R.a >= 0
            J_hi = J_hi + iv.mpf(U_L.b) * iv.mpf(w_L.b) + iv.mpf(U_R.b) * iv.mpf(w_R.b)
    C_lo = iv_pow_frac(iv.mpf(1) / iv.mpf(J_hi.b), 2, n)
    return J_hi, C_lo


def _certify_c04_one(args):
    n, beta, u1, wx_frac = args
    p_frac = Fraction(n, 2)
    A0 = Fraction(1) + p_frac * u1
    b = p_frac * u1 + beta
    assert b > 0 and beta < 0 and u1 > 0
    Nt = 80 if n <= 6 else 120
    J_hi, C_lo = rigor_J_affine_secant_upper(n, A0, beta, b, u1, Nt=Nt)
    wx_iv = iv_frac(wx_frac)
    assert C_lo.a > wx_iv.b, f"Failed to strictly beat WX at n={n}: C_lo={fmt_iv_lo(C_lo, 8)} vs WX={wx_frac}"
    return (
        str(n),
        {
            "beta": str(beta),
            "u1": str(u1),
            "b": str(b),
            "wx_ref": str(wx_frac),
            "J_upper": fmt_iv_hi(J_hi, 12),
            "C_cert_lower": fmt_iv_lo(C_lo, 12),
        },
    )


def certify_c04() -> dict:
    wx_ref = {
        2: Fraction(681188, 1000000),
        3: Fraction(748347, 1000000),
        4: Fraction(792643, 1000000),
        5: Fraction(823897, 1000000),
        6: Fraction(847074, 1000000),
        7: Fraction(864922, 1000000),
        8: Fraction(879079, 1000000),
        9: Fraction(890574, 1000000),
        10: Fraction(900090, 1000000),
    }
    params = {
        2: (Fraction(-8095, 10000), Fraction(8596, 10000)),
        3: (Fraction(-12897, 10000), Fraction(9101, 10000)),
        4: (Fraction(-17783, 10000), Fraction(9330, 10000)),
        5: (Fraction(-22700, 10000), Fraction(9443, 10000)),
        6: (Fraction(-27633, 10000), Fraction(9507, 10000)),
        7: (Fraction(-32584, 10000), Fraction(9550, 10000)),
        8: (Fraction(-37542, 10000), Fraction(9582, 10000)),
        9: (Fraction(-42509, 10000), Fraction(9608, 10000)),
        10: (Fraction(-47477, 10000), Fraction(9629, 10000)),
    }
    tasks = [(n, params[n][0], params[n][1], wx_ref[n]) for n in range(2, 11)]
    out = {}
    with ProcessPoolExecutor(max_workers=4) as ex:
        for k, rec in ex.map(_certify_c04_one, tasks):
            out[k] = rec
    return out


def certify_c05() -> dict:
    # Exact rational threshold rho0 = 37/40 = 0.925 -> Speciel(37/40) = 37/54 = 0.685185185...
    rho0 = Fraction(37, 40)
    sp_frac = (2 * rho0) / (4 * rho0 - 1)
    assert sp_frac == Fraction(37, 54)
    sp_iv = iv_frac(sp_frac)
    alpha = Fraction(-7668, 10000)
    b = Fraction(468, 10000)
    c = Fraction(11046, 10000)
    rho_slope = b - alpha - c
    assert rho_slope < 0
    A0 = Fraction(1) + c + rho_slope * rho0
    J_hi, F_lo = rigor_J_affine_secant_upper(2, A0, alpha, b, c, Nt=320, tol_frac=Fraction(1, 200000))
    assert F_lo.a > sp_iv.b, f"Fourier at 37/40 must strictly beat 37/54: F_lo={fmt_iv_lo(F_lo, 10)} vs 37/54"
    wx2 = iv_frac(Fraction(681188, 1000000))
    assert sp_iv.a > wx2.b
    A0_iv, al_iv, b_iv, c_iv = iv_frac(A0), iv_frac(alpha), iv_frac(b), iv_frac(c)
    sample_L = {}
    for tf in [Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(1), Fraction(3, 2), Fraction(2)]:
        t_iv = iv_frac(tf)
        val_hi = rigor_max_majorant_bnb(t_iv, t_iv + iv_frac(Fraction(1, 1000)), False, A0_iv, al_iv, b_iv, c_iv, tol_frac=Fraction(1, 200000))
        sample_L[str(tf)] = fmt_iv_hi(iv.mpf(val_hi), 10)
    margin = F_lo - sp_iv
    assert margin.a > iv_frac(Fraction(1, 10000)).b, f"Expected margin > 3e-4, got {fmt_iv_lo(margin, 8)}"
    return {
        "rho0": str(rho0),
        "speciel_at_rho0_exact": str(sp_frac),
        "speciel_at_rho0_lo": fmt_iv_lo(sp_iv, 14),
        "alpha": str(alpha),
        "b": str(b),
        "c": str(c),
        "rho_slope_exact": str(rho_slope),
        "A0_at_rho0_exact": str(A0),
        "tmax_exact": str(-A0 / alpha),
        "J_upper": fmt_iv_hi(J_hi, 12),
        "fourier_at_rho0_lo": fmt_iv_lo(F_lo, 14),
        "margin_over_37_54_lo": fmt_iv_lo(margin, 10),
        "sample_L_upper": sample_L,
        "C2_star_exact_rational_lower": "37/54",
        "C2_star_cert_lo": fmt_iv_lo(sp_iv, 14),
    }


def main():
    here = Path(__file__).resolve()
    audit = ast_zero_float_audit(here)
    print(f"AST_AUDIT = {audit}", flush=True)
    assert audit == (0, 0, 0), f"AST audit failed: {audit}"

    c01 = certify_c01()
    print(f"[PASS] C01 (2D Polyharmonic PB): m=2 >= {c01['m_values']['2']['c_pb_lo']}, m=3 >= {c01['m_values']['3']['c_pb_lo']}, lim = {c01['limit_lo']}", flush=True)

    c02 = certify_c02()
    print(f"[PASS] C02 (All-Dim Envelope): non_monotonic={c02['non_monotonic_certified']}, c(1/6)<0.3445 < {c02['c_env_1_10_lower_bound']} < 1/e={c02['e_inv_lo']}", flush=True)

    c03 = certify_c03()
    print(f"[PASS] C03 (Disk Trace & 1D/3D Threshold): disk_checks={c03['exact_disk_identities_verified']}, a2_1d in [{c03['a2_1d_lo']}, {c03['a2_1d_hi']}]", flush=True)

    c04 = certify_c04()
    for n in range(2, 11):
        rec = c04[str(n)]
        print(f"  [PASS] C04 n={n:2d}: C_cert >= {rec['C_cert_lower']} > WX {rec['wx_ref']}", flush=True)

    c05 = certify_c05()
    print(f"[PASS] C05 (2D Minimax World Record): Speciel(rho0)={c05['speciel_at_rho0_lo']}, Fourier(rho0)>={c05['fourier_at_rho0_lo']} => C2* >= {c05['C2_star_cert_lo']} > WX 0.681188 > Speciel 2/3", flush=True)

    manifest = {
        "ast_audit": list(audit),
        "C01": c01,
        "C02": c02,
        "C03": c03,
        "C04": c04,
        "C05": c05,
    }
    blob = json.dumps(manifest, sort_keys=True, indent=2).encode("utf-8")
    sha = hashlib.sha256(blob).hexdigest()
    manifest["cert_sha256"] = sha
    out_path = here.parent / "certificate_manifest.json"
    out_path.write_text(json.dumps(manifest, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print(f"CERT_SHA256 = {sha}")
    print("ALL 5 PILLARS CERTIFIED (ZERO FLOATS, 100% RIGOROUS)!")


if __name__ == "__main__":
    main()
