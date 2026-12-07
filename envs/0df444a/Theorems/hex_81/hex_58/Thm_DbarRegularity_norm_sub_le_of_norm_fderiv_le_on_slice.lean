-- Prove2me | Theorems.hex_81.hex_58.Thm_DbarRegularity_norm_sub_le_of_norm_fderiv_le_on_slice
-- name    : DbarRegularity.norm_sub_le_of_norm_fderiv_le_on_slice
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-06T10:44:04.021209+00:00
-- url     : https://prove2.me/theorems/8158fd07-3b72-539e-adc1-0072248eed59
-- title:
--   Lipschitz bound along a slice of a product domain in C x X
-- statement:
--   Let $X,E$ be real normed spaces, $U\subseteq\mathbb{C}$, $\rho,K\in\mathbb{R}$, and let $G:\mathbb{C}\times X\to E$ be differentiable at every point of $U\times B_X(0,\rho)$ with $\|DG\|\le K$ there. Then for every $z\in U$ and $x,x'\in B_X(0,\rho)$,
--   $$\|G(z,x')-G(z,x)\|\le K\,\|x'-x\|.$$
--
--   Role: one of the inputs of `DbarRegularity.sobolevNorm_one_superposition_remainder_le` (the $W^{1,p}$ bound for the second-order remainder of a superposition operator on the unit disk).
--
--   **Formalization Note**: $U\times B_X(0,\rho)$ is `U ×ˢ ball (0 : X) ρ`, $DG$ is `fderiv ℝ G` with the operator norm, and the conclusion is `‖G (z, x') - G (z, x)‖ ≤ K * ‖x' - x‖`.
-- source:
--   Standard (calculus in normed spaces); cf. J. Dieudonné, Foundations of Modern Analysis, Ch. VIII

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Basic

namespace DbarRegularity

open Metric

/-- Lipschitz bound along a slice `{z} × B_X(0, ρ)` of `U × B_X(0, ρ) ⊆ ℂ × X`: if `G : ℂ × X → E` is
differentiable at every point of `U ×ˢ ball 0 ρ` with `‖DG‖ ≤ K` there, then for `z ∈ U` and
`x, x' ∈ ball 0 ρ` we have `‖G (z, x') - G (z, x)‖ ≤ K ‖x' - x‖`. -/
theorem norm_sub_le_of_norm_fderiv_le_on_slice {X E : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set ℂ) (ρ K : ℝ) (G : ℂ × X → E)
    (hG : ∀ y ∈ U ×ˢ ball (0 : X) ρ, DifferentiableAt ℝ G y)
    (hK : ∀ y ∈ U ×ˢ ball (0 : X) ρ, ‖fderiv ℝ G y‖ ≤ K)
    {z : ℂ} (hz : z ∈ U) {x x' : X} (hx : x ∈ ball (0 : X) ρ) (hx' : x' ∈ ball (0 : X) ρ) :
    ‖G (z, x') - G (z, x)‖ ≤ K * ‖x' - x‖ := by
  sorry

end DbarRegularity
