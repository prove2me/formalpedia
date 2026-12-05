-- Prove2me | Theorems.hex_b0.hex_a7.Thm_FiniteEnergyPlane_exists_pos_mul_norm_sq_le_det_mul_inner_add_inner
-- name    : FiniteEnergyPlane.exists_pos_mul_norm_sq_le_det_mul_inner_add_inner
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T23:32:20.270112+00:00
-- url     : https://prove2.me/theorems/b0a7798f-0a58-5289-b00f-a319be83c7b8
-- title:
--   Quadratic Lyapunov bound for a planar linear map with positive trace and determinant
-- statement:
--   Let $A:\mathbb{C}\to\mathbb{C}$ be a real-linear map with $\operatorname{tr}A>0$ and $\det A>0$. Then there is $\kappa>0$ such that for all $w\in\mathbb{C}$
--   $$\kappa\,\|w\|^2\;\le\;\det A\,\langle w,Aw\rangle+\langle Aw,A(Aw)\rangle ,$$
--   where $\langle\cdot,\cdot\rangle$ is the real inner product of $\mathbb{C}=\mathbb{R}^2$.
--
--   Equivalently, the positive definite quadratic form $Q(w)=\det A\,\|w\|^2+\|Aw\|^2$ strictly increases along the linear flow $\dot w=Aw$: its derivative $2(\det A\langle w,Aw\rangle+\langle Aw,A^2w\rangle)$ is bounded below by $2\kappa\|w\|^2$. It provides an explicit quadratic Lyapunov function for a planar linear source.
--
--   **Formalization Note** `A : ℂ →L[ℝ] ℂ`; trace and determinant are `LinearMap.trace ℝ ℂ` and `LinearMap.det` of `A`; the inner product is `inner ℝ`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 4; U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, § 3.2

import Mathlib

namespace FiniteEnergyPlane

/-- A quadratic Lyapunov bound for a planar linear map with positive trace and determinant. If
`A : ℂ →L[ℝ] ℂ` has `tr A > 0` and `det A > 0`, then there is `κ > 0` with
`κ ‖w‖² ≤ det A · ⟪w, A w⟫ + ⟪A w, A (A w)⟫` for every `w` (real inner products). -/
theorem exists_pos_mul_norm_sq_le_det_mul_inner_add_inner (A : ℂ →L[ℝ] ℂ)
    (htr : 0 < LinearMap.trace ℝ ℂ (A : ℂ →ₗ[ℝ] ℂ)) (hdet : 0 < LinearMap.det (A : ℂ →ₗ[ℝ] ℂ)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ w : ℂ, κ * ‖w‖ ^ 2 ≤
      LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) * inner ℝ w (A w) + inner ℝ (A w) (A (A w)) := by
  sorry

end FiniteEnergyPlane
