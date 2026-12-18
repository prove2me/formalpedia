-- Prove2me | Theorems.hex_a8.hex_5f.Thm_OptCorrEqEFG_poly_ball_bound_univariate
-- name    : OptCorrEqEFG.poly_ball_bound_univariate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:39:57.731965+00:00
-- url     : https://prove2.me/theorems/a85fd1d0-c69d-56bc-8e90-19e83d5cd637
-- title:
--   Univariate ball bound (Cauchy)
-- statement:
--   The univariate case of the ball bound for integer polynomials, which follows from Cauchy's bound on the roots of a polynomial.
--
--   **Theorem.** Let $\tau\in\mathbb N$ and let $Q\in\mathbb Z[X]$ be a polynomial all of whose coefficients satisfy $|a_i|<2^{\tau}$. If $Q$ has a real root, then it has a real root $x$ with
--   $$
--   |x|\le 2^{\tau+1}.
--   $$
--   For $Q\neq0$, every real root satisfies Cauchy's bound $|x|<1+\max_{i<\deg Q}|a_i|/|a_{\deg Q}|$, and the leading coefficient is a nonzero integer. For $Q=0$ the root $x=0$ works.
--
--   This is the base case $k=1$ of the [Basu–Roy ball bound](p2m:theorem/64ae6ad5-9975-53ab-a0ac-86af099750dd). Basu–Roy reach their bounds by reducing to univariate polynomials, whose roots are then bounded exactly in this way (Basu–Pollack–Roy, Proposition 10.1 and Lemma 10.6).
-- source:
--   Basu, Pollack, Roy, Algorithms in Real Algebraic Geometry (2nd ed.), Proposition 10.1 (Cauchy bound) and Lemma 10.6; used in Basu and Roy, J. Symbolic Comput. 45 (2010), proofs of Theorems 1-2

import Mathlib

theorem OptCorrEqEFG.poly_ball_bound_univariate (τ : ℕ) (Q : Polynomial ℤ)
    (hQ : ∀ i, |Q.coeff i| < 2 ^ τ) (h : ∃ x : ℝ, Polynomial.aeval x Q = 0) :
    ∃ x : ℝ, Polynomial.aeval x Q = 0 ∧ |x| ≤ (2 : ℝ) ^ (τ + 1) := by sorry
