-- Prove2me | Theorems.hex_cf.hex_da.Thm_DeGiorgi_bilinFormIntegrand_mul_smooth_eq
-- name    : DeGiorgi.bilinFormIntegrand_mul_smooth_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:06:30.449923+00:00
-- url     : https://prove2.me/theorems/cfdab287-0582-5665-9a4c-33573dade084
-- title:
--   De Giorgi: bilin Form Integrand mul smooth eq
-- statement:
--   Pointwise expansion of the bilinear-form integrand against a smooth-product
--   witness `η · w`.
--
--   The weak gradient of `η · w` is `η · ∇w + (∇η) · w` (from `mul_smooth_bounded_p`),
--   so the bilinear-form integrand is:
--   ```
--   ⟪A∇u, ∇(η·w)⟫ = η · ⟪A∇u, ∇w⟫ + w · ⟪A∇u, ∇η⟫
--   ```
--   where `∇η` is encoded as the vector with components `(fderiv ℝ η x)(single i 1)`.
--
--   Note: this is an a.e. identity because `mul_smooth_bounded_p` produces
--   the gradient `η · ∇w + (∇η) · w` by construction.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/WeightedEstimates.lean#L40-L75
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/WeightedEstimates.lean#L40-L75

import Definitions.hex_03.hex_a7.Def_DeGiorgi_WeakFormulation_ExistenceTheory
import Definitions.hex_af.hex_d9.Def_DeGiorgi_WeakFormulation_WeightedEstimates
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.bilinFormIntegrand_mul_smooth_eq
    {Ω : Set E} (hΩ : IsOpen Ω)
    {u w η : E → ℝ}
    (A : EllipticCoeff d Ω)
    (hu : MemW1pWitness 2 u Ω)
    (hw : MemW1pWitness 2 w Ω)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hη_bound : ∀ x, |η x| ≤ C₀)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ C₁)
    (hp : (1 : ENNReal) ≤ 2) :
    ∀ x, bilinFormIntegrandOfCoeff A hu
        (hw.mul_smooth_bounded_p (d := d) hp hΩ hη hC₀ hC₁ hη_bound hη_grad_bound) x =
      η x * bilinFormIntegrandOfCoeff A hu hw x +
      w x * ⟪matMulE (A.a x) (hu.weakGrad x),
        (WithLp.toLp 2 fun i =>
          (fderiv ℝ η x) (EuclideanSpace.single i 1) : E)⟫_ℝ := by sorry
