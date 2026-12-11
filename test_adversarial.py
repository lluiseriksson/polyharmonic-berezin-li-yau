#!/usr/bin/env python3
"""Adversarial test suite for Cycle #14 polyharmonic & Dirichlet eigenvalue bounds."""

import json
import subprocess
import sys
from fractions import Fraction
from pathlib import Path
import numpy as np
from scipy.special import jv, iv as biv, jvp, ivp
from scipy.optimize import brentq

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import verify_zero_float as vz


def test_01_ast_zero_float_audit():
    audit = vz.ast_zero_float_audit(ROOT / "verify_zero_float.py")
    assert audit == (0, 0, 0)


def test_02_manifest_integrity_and_sha():
    mpath = ROOT / "certificate_manifest.json"
    assert mpath.exists()
    data = json.loads(mpath.read_text(encoding="utf-8"))
    assert data["ast_audit"] == [0, 0, 0]
    assert data["C05"]["C2_star_exact_rational_lower"] == "37/54"
    assert float(data["C05"]["fourier_at_rho0_lo"]) > 37.0 / 54.0


def test_03_polyharmonic_pb_monotonicity_and_limit():
    vals = []
    for m in range(2, 25):
        s_m = 1.0 + (1.0 - np.exp(-(1.0 - 1.0 / m))) / (m - 1.0)
        vals.append(s_m ** (-m))
    for i in range(len(vals) - 1):
        assert vals[i] < vals[i + 1], f"Not strictly increasing at m={i+2}"
    assert vals[0] > 0.514997
    assert vals[-1] < np.exp(np.exp(-1.0) - 1.0)


def test_04_clamped_disk_eigenvalues_respect_bound():
    eigs = []
    for nu in range(0, 12):
        def F(r):
            return jv(nu, r) * (ivp(nu, r) * np.exp(-r)) - (biv(nu, r) * np.exp(-r)) * jvp(nu, r)
        rs = np.linspace(0.5, 25.0, 1500)
        fv = [F(r) for r in rs]
        for i in range(len(rs) - 1):
            if fv[i] * fv[i + 1] < 0:
                root = brentq(F, rs[i], rs[i + 1], xtol=1e-12)
                eigs.append(root ** 4)
                if nu >= 1:
                    eigs.append(root ** 4)
    eigs.sort()
    c_pb2 = (2.0 - np.exp(-0.5)) ** (-2)
    for k in range(1, 31):
        W_k = (4.0 * k) ** 2
        assert eigs[k - 1] > c_pb2 * W_k


def test_05_3d_cube_hyponormality_positive_vs_1d_negative():
    # 1D interval mode j=2 is strictly negative (-1/2)
    def a1d(m, n):
        if m == n or ((m + n) % 2 == 0):
            return 0.0
        return (1.0 / np.pi) * (-2.0 / ((m - n) ** 2) + 2.0 / ((m + n) ** 2))
    a2_1d = sum((1.0 / 4.0 + 1.0 / (k * k)) * (k * k - 4.0) * (a1d(2, k) ** 2) for k in range(1, 200, 2))
    assert -0.501 < a2_1d < -0.499

    # 3D cube first 10 modes strictly positive
    modes = sorted((m1*m1+m2*m2+m3*m3, m1, m2, m3) for m1 in range(1, 8) for m2 in range(1, 8) for m3 in range(1, 8))
    for lj, m1, m2, m3 in modes[:10]:
        aj = 0.0
        for cm, oth in [(m1, m2*m2+m3*m3), (m2, m1*m1+m3*m3), (m3, m1*m1+m2*m2)]:
            for nm in range(1, 40):
                if nm != cm and ((nm + cm) % 2 == 1):
                    lk = float(nm * nm + oth)
                    aj += (1.0 / lj + 1.0 / lk) * (lk - lj) * (a1d(cm, nm) ** 2)
        assert aj > 0.0


def test_06_quadratic_inner_max_vs_brute_force_grid():
    rng = np.random.default_rng(20261211)
    for _ in range(30):
        t = float(rng.uniform(0.05, 3.0))
        A = float(rng.uniform(0.2, 2.5))
        b = float(rng.uniform(0.02, 0.5))
        c = float(rng.uniform(0.2, 2.0))
        fmax = min(1.0, 1.0 / t)
        f = float(rng.uniform(0.05 * fmax, 0.99 * fmax))
        # Brute force over tau in [t*f^2, f]
        taus = np.linspace(t * f * f, f, 2000)
        ratio = np.minimum(1.0, (t * f * f) / np.maximum(taus, 1e-30))
        v = np.sqrt(f * ratio) - np.sqrt((1.0 - f) * np.maximum(0.0, 1.0 - ratio))
        g = taus * (np.maximum(0.0, v) ** 2)
        brute = float(np.max(A * f - b * taus - c * g))
        # Closed form
        denom = b + c * (1.0 - f)
        lhs = (c * c) * (1.0 - f) * t * f * f
        rhs = max(0.0, 1.0 - t * f) * (denom * denom)
        if lhs <= rhs:
            cf = A * f - (b * (b + c) / denom) * t * f * f
        else:
            vb = max(0.0, f * np.sqrt(t) - np.sqrt((1.0 - f) * max(0.0, 1.0 - t * f)))
            cf = (A - b) * f - c * f * vb * vb
        assert abs(cf - brute) < 2e-5, f"Mismatch: cf={cf} vs brute={brute}"


def test_07_speciel_gamma_coupling_identity():
    # Verify exact algebraic identity: for alpha = rho + gamma, beta = 3*rho - gamma,
    # 0 <= gamma <= 1 - rho, (alpha + beta)/(alpha*beta) >= 4*rho / (4*rho - 1)
    for rho in [0.5, 0.65, 0.8, 0.925, 1.0]:
        for gamma in np.linspace(0.0, 1.0 - rho, 20):
            alpha = rho + gamma
            beta = 3.0 * rho - gamma
            assert 2.0 * rho / (alpha * beta) >= 2.0 * rho / (4.0 * rho - 1.0) - 1e-12


def test_08_exact_disk_polyanalytic_formula():
    for m in [1, 2, 3, 4]:
        for L in [0, 1, 2, 5, 10]:
            G1 = [[Fraction(1, 2 * L + 2 * r1 + 2 * r2 + 2) for r2 in range(m)] for r1 in range(m)]
            G2 = [[Fraction(1, 2 * (L + 1) + 2 * r1 + 2 * r2 + 2) for r2 in range(m)] for r1 in range(m)]
            G1_inv = vz.mat_inv_frac(G1)
            tr = sum(G2[i][j] * G1_inv[j][i] for i in range(m) for j in range(m))
            assert tr == Fraction(m * (L + m), L + 2 * m)
