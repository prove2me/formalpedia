-- Prove2me | Theorems.hex_d3.hex_9b.Thm_IDPDilation_theorem_21_weak_duality
-- name    : IDPDilation.theorem_21_weak_duality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:07.730633+00:00
-- url     : https://prove2.me/theorems/d39bee50-ca8f-52f4-a30a-b4611569b436
-- title:
--   Weak duality for the bounded LP (26) and nonpositivity of recession directions (proof of Lig26 Theorem 21)
-- statement:
--   Let $X_R\in\mathbb R^{m_R\times n_R}$, $Y_R\in\mathbb R^{k\times n_R}$, $b_R\in\mathbb R^{m_R}$, $u_R,c_R\in\mathbb R^{n_R}$, and let $x\in\mathbb R^{n_R}$ be feasible for (26) at $y\in\mathbb R^k$:
--
--   $$X_Rx=b_R,\qquad Y_Rx=y,\qquad 0\le x\le u_R .$$
--
--   Let $z=[z_X;z_Y;z_u]\in\mathbb R^{m_R}\times\mathbb R^k\times\mathbb R^{n_R}$ with $z_u\le0$, and write $v(y)=[b_R;y;u_R]$, so that $v(y)^\top z=b_R^\top z_X+y^\top z_Y+u_R^\top z_u$. Then:
--
--   1. **(weak duality)** if $z\in P$, i.e. $X_R^\top z_X+Y_R^\top z_Y+z_u\le c_R$, then
--   $$v(y)^\top z\le c_R^\top x ;$$
--   2. **(recession directions)** if $z\in\operatorname{rec}(P)$, i.e. $X_R^\top z_X+Y_R^\top z_Y+z_u\le 0$, then
--   $$v(y)^\top z\le 0 .$$
--
--   Consequently, whenever (26) is feasible at $y$, both terms of the surrogate objective $g(y)$ of (27) are at most $g'(y)$ (the second because $\beta\ge0$), so $g(y)\le g'(y)$. This is the weak-duality half of the statement "if $g'(y)<\infty$ then $g(y)=g'(y)$" in the proof of Theorem 21 of [Lig26].
--
--   **Formalization Note** Vector inequalities are coordinatewise, $^\top$ is `Matrix.transpose`, and products are `mulVec` / `⬝ᵥ`.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix C, p. 39, proof of Theorem 21: 'A dual linear program of (26) is max{v(y)^⊤ z | z ∈ P} for v(y) = [b_R; y; u_R] and the polyhedron P = {[z_X; z_Y; z_u] ∈ R^{m_R} × R^k × R^{n_R}_{≤0} : X_R^⊤ z_X + Y_R^⊤ z_Y + z_u ≤ c_R} … Duality shows that if g′(y) < ∞, then g(y) = g′(y).' (weak-duality half, and the recession-cone part of (27)).

import Mathlib

namespace IDPDilation

theorem theorem_21_weak_duality {mR k nR : ℕ} (X : Matrix (Fin mR) (Fin nR) ℝ)
    (Y : Matrix (Fin k) (Fin nR) ℝ) (bR : Fin mR → ℝ) (uR c : Fin nR → ℝ)
    (y : Fin k → ℝ) (x : Fin nR → ℝ) (hX : X.mulVec x = bR) (hY : Y.mulVec x = y)
    (h0 : 0 ≤ x) (hu : x ≤ uR) (zX : Fin mR → ℝ) (zY : Fin k → ℝ) (zu : Fin nR → ℝ)
    (hzu : zu ≤ 0) :
    (X.transpose.mulVec zX + Y.transpose.mulVec zY + zu ≤ c →
      bR ⬝ᵥ zX + y ⬝ᵥ zY + uR ⬝ᵥ zu ≤ c ⬝ᵥ x) ∧
    (X.transpose.mulVec zX + Y.transpose.mulVec zY + zu ≤ 0 →
      bR ⬝ᵥ zX + y ⬝ᵥ zY + uR ⬝ᵥ zu ≤ 0) := by sorry

end IDPDilation
