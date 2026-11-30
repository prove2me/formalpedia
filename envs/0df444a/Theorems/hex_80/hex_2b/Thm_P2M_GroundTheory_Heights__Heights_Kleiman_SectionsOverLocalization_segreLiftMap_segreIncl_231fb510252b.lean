-- Prove2me | Theorems.hex_80.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreLiftMap_segreIncl_231fb510252b
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreLiftMap_segreIncl_231fb510252b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:34:13.837128+00:00
-- url     : https://prove2.me/theorems/802b787b-9e77-5b4d-acb4-b3de0bcb5ff9
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Lift Map segre Incl 231fb510252b: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Lift Map seg
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Lift Map segre Incl 231fb510252b construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Lift Map segre Incl 231fb510252b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/RingKrullDimSegreLift.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/RingKrullDimSegreLift.lean#L16-L24

import Mathlib
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_0f.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailTer
import Definitions.hex_28.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RingKrullDimSegreLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsRelevant)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
noncomputable section
variable {F : Type} [Field F] {K : Type} [Fintype K] {ι : K → Type}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreLiftMap_segreIncl_231fb510252b (W : Ideal (MRing ι F)) (s : MRing ι F) :
    segreLiftMap ι F W (segreIncl ι F s) = Polynomial.C (Ideal.Quotient.mk W s) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«segreLiftMap_segreIncl» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreLiftMap_segreIncl_231fb510252b
