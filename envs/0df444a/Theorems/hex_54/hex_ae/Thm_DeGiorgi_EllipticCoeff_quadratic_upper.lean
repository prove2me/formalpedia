-- Prove2me | Theorems.hex_54.hex_ae.Thm_DeGiorgi_EllipticCoeff_quadratic_upper
-- name    : DeGiorgi.EllipticCoeff.quadratic_upper
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:37:19.400394+00:00
-- url     : https://prove2.me/theorems/54aebaa8-c556-540e-90d1-f654ac395ce3
-- title:
--   Elliptic Coeff: quadratic upper
-- statement:
--   Pointwise quadratic upper bound derived from the mixed bound.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/EllipticCoefficients.lean#L189-L215
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/EllipticCoefficients.lean#L189-L215

import Definitions.hex_11.hex_84.Def_DeGiorgi_Foundations
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
open DeGiorgi
open DeGiorgi.EllipticCoeff
variable {d : ℕ} [NeZero d] {Ω : Set (AmbientSpace d)} (A : EllipticCoeff d Ω)

theorem DeGiorgi.EllipticCoeff.quadratic_upper :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict Ω), ∀ ξ : AmbientSpace d,
      ⟪ξ, matMulE (A.a x) ξ⟫_ℝ ≤ A.Λ * ‖ξ‖ ^ 2 := by sorry
