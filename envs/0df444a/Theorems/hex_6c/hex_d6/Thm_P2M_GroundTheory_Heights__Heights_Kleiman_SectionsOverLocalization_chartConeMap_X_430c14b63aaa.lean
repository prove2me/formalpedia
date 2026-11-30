-- Prove2me | Theorems.hex_6c.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartConeMap_X_430c14b63aaa
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartConeMap_X_430c14b63aaa
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:32:37.187316+00:00
-- url     : https://prove2.me/theorems/6cd66e49-298f-569b-8f9e-1cee979adcd7
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Cone Map X 430c14b63aaa: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Cone Map X 430c14b63a
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Cone Map X 430c14b63aaa construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Cone Map X 430c14b63aaa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TrdegEqOfLeOfIsAlgebraic.lean#L115-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TrdegEqOfLeOfIsAlgebraic.lean#L115-L117

import Mathlib
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_7f.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TrdegEqOfLeOfIsAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver chartRingOver)
variable {F : Type} [Field F] {Ω : Type} [Field Ω] [Algebra F Ω]
variable {K : Type} {ι : K → Type}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartConeMap_X_430c14b63aaa (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (k : K) :
    chartConeMap (F := F) y c (X k) = MvPolynomial.C (y ⟨k, c k⟩) * X k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«chartConeMap_X» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartConeMap_X_430c14b63aaa
