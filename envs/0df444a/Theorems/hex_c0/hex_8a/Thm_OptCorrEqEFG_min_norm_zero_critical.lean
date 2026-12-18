-- Prove2me | Theorems.hex_c0.hex_8a.Thm_OptCorrEqEFG_min_norm_zero_critical
-- name    : OptCorrEqEFG.min_norm_zero_critical
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:47:10.439314+00:00
-- url     : https://prove2.me/theorems/c08a013a-c466-58c3-800c-4885013ff6db
-- title:
--   Critical-point condition at a minimal-norm real zero
-- statement:
--   Critical-point condition at a real zero of minimal norm.
--
--   **Theorem.** Let $Q\in\mathbb R[X_1,\dots,X_k]$ and let $x\in\mathbb R^k$ be a zero of $Q$ of minimal Euclidean norm, i.e. $Q(x)=0$ and
--   $$
--   \sum_i x_i^2\le\sum_i y_i^2\qquad\text{for every } y\in\mathbb R^k \text{ with } Q(y)=0 .
--   $$
--   Then $x$ and the gradient $\nabla Q(x)$ are linearly dependent: for all indices $i,j$,
--   $$
--   x_i\,\frac{\partial Q}{\partial X_j}(x)=x_j\,\frac{\partial Q}{\partial X_i}(x).
--   $$
--
--   This is the Fritz John (Lagrange multiplier) condition for minimizing the squared distance $\|y\|^2$ on the real hypersurface $Z(Q)$. It says that the minimal-norm zero is a critical point of the distance function on $Z(Q)$, so it lies on the algebraic set cut out by $Q=0$ together with the $2\times 2$ minors $x_iQ_{X_j}-x_jQ_{X_i}$. This polynomial system is the starting point of the critical-point method of Grigor'ev–Vorobjov and Basu–Pollack–Roy, used to bound the size of real solutions of polynomial systems.
--
--   **Formalization Note** The condition is stated by the vanishing $2\times2$ minors, which also covers the degenerate case $\nabla Q(x)=0$ (singular points).
-- source:
--   Basu, Pollack, Roy, Algorithms in Real Algebraic Geometry (2nd ed.), Section 13.1 (critical points of the distance function / Lagrange condition), used in the proof of Basu–Roy, Bounding the radii of balls meeting every connected component of semi-algebraic sets, J. Symbolic Comput. 45 (2010), Theorem 2

import Mathlib

theorem OptCorrEqEFG.min_norm_zero_critical (k : ℕ) (Q : MvPolynomial (Fin k) ℝ) (x : Fin k → ℝ)
    (hx : MvPolynomial.eval x Q = 0)
    (hmin : ∀ y : Fin k → ℝ, MvPolynomial.eval y Q = 0 → ∑ i, x i ^ 2 ≤ ∑ i, y i ^ 2) :
    ∀ i j, x i * MvPolynomial.eval x (MvPolynomial.pderiv j Q) =
      x j * MvPolynomial.eval x (MvPolynomial.pderiv i Q) := by sorry
