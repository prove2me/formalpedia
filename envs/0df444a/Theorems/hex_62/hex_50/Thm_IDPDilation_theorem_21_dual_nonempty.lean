-- Prove2me | Theorems.hex_62.hex_50.Thm_IDPDilation_theorem_21_dual_nonempty
-- name    : IDPDilation.theorem_21_dual_nonempty
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:34:02.169127+00:00
-- url     : https://prove2.me/theorems/62505b30-ccc7-57bf-a613-478d3425127b
-- title:
--   The dual polyhedron $P$ of the bounded LP (26) is never empty, so strong duality holds for every feasible $y$ (proof of Lig26 Theorem 21)
-- statement:
--   Let $X_R\in\mathbb R^{m_R\times n_R}$, $Y_R\in\mathbb R^{k\times n_R}$, $b_R\in\mathbb R^{m_R}$ and $u_R,c_R\in\mathbb R^{n_R}$, and let
--
--   $$P=\{[z_X;z_Y;z_u] : z_u\le0,\ X_R^\top z_X+Y_R^\top z_Y+z_u\le c_R\}$$
--
--   be the dual polyhedron of the bounded LP (26) of [Lig26]. Then:
--
--   1. $P\neq\emptyset$; for instance $z=[0;0;\min(c_R,0)]\in P$, with the minimum taken coordinatewise;
--   2. consequently, for every $y\in\mathbb R^k$ at which (26) is feasible, there are an optimal solution $x^*$ of (26) and an optimal dual solution $z^*\in P$ with $c_R^\top x^*=v(y)^\top z^*$, where $v(y)=[b_R;y;u_R]$.
--
--   Thus the case $P=\emptyset$ treated in the proof of Theorem 21 of [Lig26] never occurs: thanks to the upper bounds $x\le u_R$, the dual is always feasible, and the emptiness test can be dropped. Item 2 is `IDPDilation.theorem_21_strong_duality` without its hypothesis $P\neq\emptyset$.
--
--   **Formalization Note** Vector inequalities are coordinatewise; the three dual blocks are separate vectors.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix C, p. 39, proof of Theorem 21: 'P = {[z_X; z_Y; z_u] ∈ R^{m_R} × R^k × R^{n_R}_{≤0} : X_R^⊤ z_X + Y_R^⊤ z_Y + z_u ≤ c_R}. Since (26) is either finite or infeasible, P = ∅ implies that (26) is infeasible for all y, which in turn implies that (25) is infeasible. We can check whether P is empty in polynomial time, which shows that it suffices to focus on the case where P ≠ ∅.'

import Mathlib

namespace IDPDilation

theorem theorem_21_dual_nonempty {mR k nR : ℕ} (X : Matrix (Fin mR) (Fin nR) ℝ)
    (Y : Matrix (Fin k) (Fin nR) ℝ) (bR : Fin mR → ℝ) (uR c : Fin nR → ℝ) :
    (∃ (zX : Fin mR → ℝ) (zY : Fin k → ℝ) (zu : Fin nR → ℝ),
      zu ≤ 0 ∧ X.transpose.mulVec zX + Y.transpose.mulVec zY + zu ≤ c) ∧
    ∀ y : Fin k → ℝ, (∃ x : Fin nR → ℝ, X.mulVec x = bR ∧ Y.mulVec x = y ∧ 0 ≤ x ∧ x ≤ uR) →
      ∃ (x : Fin nR → ℝ) (zX : Fin mR → ℝ) (zY : Fin k → ℝ) (zu : Fin nR → ℝ),
        (X.mulVec x = bR ∧ Y.mulVec x = y ∧ 0 ≤ x ∧ x ≤ uR) ∧
        (zu ≤ 0 ∧ X.transpose.mulVec zX + Y.transpose.mulVec zY + zu ≤ c) ∧
        c ⬝ᵥ x = bR ⬝ᵥ zX + y ⬝ᵥ zY + uR ⬝ᵥ zu ∧
        (∀ x' : Fin nR → ℝ, X.mulVec x' = bR → Y.mulVec x' = y → 0 ≤ x' → x' ≤ uR →
          c ⬝ᵥ x ≤ c ⬝ᵥ x') ∧
        (∀ (zX' : Fin mR → ℝ) (zY' : Fin k → ℝ) (zu' : Fin nR → ℝ), zu' ≤ 0 →
          X.transpose.mulVec zX' + Y.transpose.mulVec zY' + zu' ≤ c →
          bR ⬝ᵥ zX' + y ⬝ᵥ zY' + uR ⬝ᵥ zu' ≤ bR ⬝ᵥ zX + y ⬝ᵥ zY + uR ⬝ᵥ zu) := by sorry

end IDPDilation
