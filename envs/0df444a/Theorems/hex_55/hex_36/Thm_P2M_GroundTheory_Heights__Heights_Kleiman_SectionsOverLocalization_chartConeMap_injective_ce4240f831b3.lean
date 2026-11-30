-- Prove2me | Theorems.hex_55.hex_36.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartConeMap_injective_ce4240f831b3
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartConeMap_injective_ce4240f831b3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:32:30.606123+00:00
-- url     : https://prove2.me/theorems/553693b9-76a6-5a52-90fb-f7bc7b7aac62
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Cone Map injective ce4240f831b3: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Cone Map inje
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Cone Map injective ce4240f831b3 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Cone Map injective ce4240f831b3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TrdegEqOfLeOfIsAlgebraic.lean#L123-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TrdegEqOfLeOfIsAlgebraic.lean#L123-L134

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartConeMap_injective_ce4240f831b3 (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) :
    Function.Injective (chartConeMap (F := F) y c) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«chartConeMap_injective» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartConeMap_injective_ce4240f831b3
