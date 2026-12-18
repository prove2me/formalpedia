-- Prove2me | Theorems.hex_64.hex_ae.Thm_OptCorrEqEFG_poly_ball_bound
-- name    : OptCorrEqEFG.poly_ball_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:35:06.380984+00:00
-- url     : https://prove2.me/theorems/64ae6ad5-9975-53ab-a0ac-86af099750dd
-- title:
--   Basu–Roy ball bound for a quartic integer polynomial
-- statement:
--   The Basu–Roy bound on the radius of a ball meeting the real zero set of a single integer polynomial, in a simplified form for polynomials of degree at most $4$.
--
--   **Theorem.** There is an absolute constant $c\in\mathbb N$ with the following property. Let $k\ge0$ and $\tau\ge1$, and let $Q\in\mathbb Z[X_1,\dots,X_k]$ be a polynomial of total degree at most $4$ whose coefficients all satisfy $|a|<2^{\tau}$, i.e. have bit size at most $\tau$. If $Q$ has a real zero, then it has a real zero $x\in\mathbb R^k$ with
--   $$
--   |x_i|\le 2^{\tau\cdot 2^{c(k+1)}}\qquad(i=1,\dots,k).
--   $$
--
--   Basu and Roy prove more: every semi-algebraically connected component of $\{Q=0\}\subseteq\mathbb R^k$ meets the ball centred at the origin of radius
--   $$
--   \Big((2DN(2N-1)+1)\,2^{(2N-1)\tau'+N^2\,\mathrm{bit}(N+1)}\Big)^{1/2},
--   $$
--   where $d'=\max(2(d+1),6)$, $D=kd'-2(k-1)$, $N=d'(d'-1)^{k-1}$ and $\tau'=2ND\tau+N(\rho+\rho')$, with $\rho,\rho'$ of order $O(kD\log N)$. For $d\le4$ the logarithm of this radius is at most $\tau\cdot C^{k+1}$ for an absolute constant $C$, which gives the displayed form.
--
--   This is the quantitative core of the existential theory of the reals over compact domains. The ball bound for quadratic systems follows by applying it to the sum of squares of the distinct equations.
--
--   **Formalization Note** Real evaluation is `MvPolynomial.aeval`. The bound is stated in the sup norm, which follows from the Euclidean bound.
-- source:
--   Basu and Roy, Bounding the radii of balls meeting every connected component of semi-algebraic sets, J. Symbolic Comput. 45 (2010) 1270-1279, Theorem 2 (Section 2.2), specialised to degree d <= 4; see also Basu, Pollack, Roy, Algorithms in Real Algebraic Geometry, Theorem 13.14

import Mathlib

theorem OptCorrEqEFG.poly_ball_bound : ∃ c : ℕ, ∀ (k τ : ℕ) (Q : MvPolynomial (Fin k) ℤ),
    1 ≤ τ → Q.totalDegree ≤ 4 → (∀ m, |Q.coeff m| < 2 ^ τ) →
    (∃ x : Fin k → ℝ, MvPolynomial.aeval x Q = 0) →
    ∃ x : Fin k → ℝ, MvPolynomial.aeval x Q = 0 ∧ ∀ i, |x i| ≤ (2 : ℝ) ^ (τ * 2 ^ (c * (k + 1))) := by sorry
