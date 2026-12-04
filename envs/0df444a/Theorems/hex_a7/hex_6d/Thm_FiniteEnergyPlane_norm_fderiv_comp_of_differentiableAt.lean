-- Prove2me | Theorems.hex_a7.hex_6d.Thm_FiniteEnergyPlane_norm_fderiv_comp_of_differentiableAt
-- name    : FiniteEnergyPlane.norm_fderiv_comp_of_differentiableAt
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T10:39:44.567877+00:00
-- url     : https://prove2.me/theorems/a76da25c-ad39-570b-8799-d83e9472e1ab
-- title:
--   Operator norm of the derivative under a holomorphic change of variables
-- statement:
--   Let $E$ be a real normed space, $f:\mathbb{C}\to\mathbb{C}$ complex differentiable at $w$ and $u:\mathbb{C}\to E$ real differentiable at $f(w)$. Then
--   $$\|D(u\circ f)(w)\|=|f'(w)|\,\|Du(f(w))\|,$$
--   where $\|\cdot\|$ is the operator norm of a real-linear map $\mathbb{C}\to E$.
--
--   Role: transfers pointwise derivative bounds through conformal changes of variables (Möbius maps, exponentials, translations).
--
--   **Formalization Note** `‖fderiv ℝ (fun z => u (f z)) w‖ = ‖deriv f w‖ * ‖fderiv ℝ u (f w)‖`.
-- source:
--   Elementary

import Mathlib.Analysis.Complex.RealDeriv

namespace FiniteEnergyPlane


/-- The operator norm of the derivative under a holomorphic change of variables. If `f : ℂ → ℂ` is
complex differentiable at `w` and `u : ℂ → E` is real differentiable at `f w`, then
`‖D(u ∘ f)(w)‖ = |f'(w)| · ‖Du(f w)‖`. -/
theorem norm_fderiv_comp_of_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u : ℂ → E) (f : ℂ → ℂ) (w : ℂ) (hf : DifferentiableAt ℂ f w)
    (hu : DifferentiableAt ℝ u (f w)) :
    ‖fderiv ℝ (fun z => u (f z)) w‖ = ‖deriv f w‖ * ‖fderiv ℝ u (f w)‖ := by
  sorry

end FiniteEnergyPlane
