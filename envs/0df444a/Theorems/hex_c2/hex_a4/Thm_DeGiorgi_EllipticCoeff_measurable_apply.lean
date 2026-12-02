-- Prove2me | Theorems.hex_c2.hex_a4.Thm_DeGiorgi_EllipticCoeff_measurable_apply
-- name    : DeGiorgi.EllipticCoeff.measurable_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:37:34.279414+00:00
-- url     : https://prove2.me/theorems/c2a43414-a7e3-5158-b4eb-6e62dfcddb8c
-- title:
--   Elliptic Coeff: measurable apply
-- statement:
--   The Elliptic Coeff construction uses the measurable apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/EllipticCoefficients.lean#L120-L122
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/EllipticCoefficients.lean#L120-L122

import Definitions.hex_11.hex_84.Def_DeGiorgi_Foundations
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
open DeGiorgi
open DeGiorgi.EllipticCoeff
variable {d : ℕ} [NeZero d] {Ω : Set (AmbientSpace d)} (A : EllipticCoeff d Ω)

theorem DeGiorgi.EllipticCoeff.measurable_apply (i j : Fin d) :
    Measurable (fun x => A.a x i j) := by sorry
