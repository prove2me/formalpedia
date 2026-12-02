-- Prove2me | Theorems.hex_5a.hex_11.Thm_DeGiorgi_EllipticCoeff_ae_coercive_inv_nonneg
-- name    : DeGiorgi.EllipticCoeff.ae_coercive_inv_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:37:32.911288+00:00
-- url     : https://prove2.me/theorems/5a1133fb-ee6c-55f1-849a-f641363bf4d2
-- title:
--   Elliptic Coeff: ae coercive inv nonneg
-- statement:
--   The Elliptic Coeff construction uses the ae coercive inv nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/EllipticCoefficients.lean#L111-L118
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/EllipticCoefficients.lean#L111-L118

import Definitions.hex_11.hex_84.Def_DeGiorgi_Foundations
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
open DeGiorgi
open DeGiorgi.EllipticCoeff
variable {d : ℕ} [NeZero d] {Ω : Set (AmbientSpace d)} (A : EllipticCoeff d Ω)

theorem DeGiorgi.EllipticCoeff.ae_coercive_inv_nonneg :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict Ω), ∀ ξ : AmbientSpace d,
      0 ≤ ⟪ξ, matMulE ((A.a x)⁻¹) ξ⟫_ℝ := by sorry
