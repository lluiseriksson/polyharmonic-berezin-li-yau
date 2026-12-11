# Polyanalytic Berger–Shaw Traces, All-Dimension Complex-Structure Hyponormality, and Improved Individual Berezin–Li–Yau Constants for Polyharmonic and Dirichlet Laplacians

**AIRR Record:** [`ARR-2026-53N9ZC7X1E9MNS8T`](https://airr.science/papers/ARR-2026-53N9ZC7X1E9MNS8T/) (`v1`)  
**Author:** Lluís Eriksson  
**License:** MIT (code) / CC-BY-4.0 (manuscript) / CC0-1.0 (certificate data)

## Overview

Companion code, zero-float interval certificates, adversarial test suite, and standalone `Init`-only Lean 4.36.0 formalization for:

> **Lluís Eriksson (2026).** *Polyanalytic Berger–Shaw Traces, All-Dimension Complex-Structure Hyponormality, and Improved Individual Berezin–Li–Yau Constants for Polyharmonic and Dirichlet Laplacians.* `ARR-2026-53N9ZC7X1E9MNS8T`.

### Main Certified Results

1. **Planar Polyharmonic Berger–Shaw Bound (Theorem 1.1):** For every finite-measure open set $\Omega \subset \mathbb{R}^2$, every $m \ge 2$, and every $k \ge 1$,
   $$\lambda_k^{(m)}(\Omega) \ge c_{2,m}^{\mathrm{PB}}\left(\frac{4\pi k}{|\Omega|}\right)^m, \qquad c_{2,m}^{\mathrm{PB}} := \left(1 + \frac{1 - e^{-(1 - 1/m)}}{m - 1}\right)^{-m} > \frac{1}{2},$$
   strictly increasing in $m > 1$ to $e^{e^{-1} - 1} = 0.5314636\ldots$ (`m=2`: `0.51499755`, `+54.50%` over Levine–Protter $1/3$, `+9.70%` over $(37/54)^2$; `m=3`: `0.52033275`, `+108.13%` over $1/4$).
2. **All-Dimension Polyharmonic Envelope & Non-Monotonic Dip (Theorem 1.2 & Proposition 3.1):** For all $n \ge 2$ and integer $m \ge 1$ ($q = n/(2m)$), $\lambda_k^{(m)} \ge c^{\mathrm{env}}(q) W_k^{(m)} > \frac{q}{q+1} W_k^{(m)}$ with $\lim_{q \to 0^+} c^{\mathrm{env}}(q) = e^{-1}$ and certified non-monotonicity $c^{\mathrm{env}}(1/6) < 0.3445 < 0.349245 < c^{\mathrm{env}}(1/10) < e^{-1}$.
3. **All-Dimension Complex-Structure Hyponormality (Theorem 1.3):** All $\binom{n}{2}$ coordinate operators $M_{\alpha\beta}u = (x_\alpha + i x_\beta)u$ are hyponormal on $H_0^m(\Omega)$ for all $n \ge 2, m \ge 1$, yielding $a_j^{(m)} \ge 0$ (sharp threshold $n \ge 2$: witnessed by $a_2^{(1)} = -1/2 < 0$ on $(0, \pi)$).
4. **Three-Density Coupled Fourier Projection & Planar $37/54$ Dirichlet Bound (Theorem 1.4):** Strictly beats Wang–Xie (`arXiv:2611.01741`) in every dimension $n = 2,\dots,10$ (`C04`), refines Speciel (`arXiv:2610.05636`) via exact $(\rho, \gamma)$ coupling, and proves $\lambda_k(\Omega) \ge \frac{37}{54}\frac{4\pi k}{|\Omega|} = 0.685185\ldots\cdot\frac{4\pi k}{|\Omega|}$ for all planar finite-measure open sets (`C05`).

## Independent Reproduction

```bash
# 1. Zero-float interval certifier (AST_AUDIT=(0,0,0), C01-C05)
python verify_zero_float.py

# 2. Adversarial test suite (8/8 checks)
pytest -v -W error test_adversarial.py

# 3. Standalone Init-only Lean 4.36.0 formalization (61/61 theorems, 0 sorryAx)
lean -DwarningAsError=true PolyharmonicBerezinLiYau.lean
```

## Artifact Inventory

| File | Description |
|---|---|
| `paper.tex` / `paper.pdf` | Canonical LaTeX source and compiled PDF (`ARR-2026-53N9ZC7X1E9MNS8T`) |
| `fig_polyharmonic_bly.png` | 4-panel publication summary figure |
| `verify_zero_float.py` | AST-audited zero-float `mpmath.iv` + `Fraction` certifier (`C01`–`C05`) |
| `certificate_manifest.json` | Certified manifest (`SHA-256: de7585c81226651371fda6236f7db11998ca0b12ccfea2525c43a590f05d45e5`) |
| `test_adversarial.py` | 8 adversarial `pytest` checks (disk Bessel spectrum, 1D vs 3D hyponormality, Monte Carlo Lemma 5.2, 28 exact rational disk traces) |
| `PolyharmonicBerezinLiYau.lean` | 61 standalone `Init`-only Lean 4.36.0 theorems |
