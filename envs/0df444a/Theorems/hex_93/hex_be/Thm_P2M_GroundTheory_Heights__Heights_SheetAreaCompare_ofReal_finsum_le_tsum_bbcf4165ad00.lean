-- Prove2me | Theorems.hex_93.hex_be.Thm_P2M_GroundTheory_Heights__Heights_SheetAreaCompare_ofReal_finsum_le_tsum_bbcf4165ad00
-- name    : P2M_GroundTheory_Heights__Heights_SheetAreaCompare_ofReal_finsum_le_tsum_bbcf4165ad00
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:19:50.606265+00:00
-- url     : https://prove2.me/theorems/93be5163-23ed-48be-aac6-72c459c04e08
-- title:
--   P2 M Ground Theory Heights  Heights Sheet Area Compare of Real finsum le tsum bbcf4165ad00: P2 M Ground Theory Heights  Heights Sheet Area Compare of Real finsum le tsum bbcf4165ad00
-- statement:
--   The P2 M Ground Theory Heights  Heights Sheet Area Compare of Real finsum le tsum bbcf4165ad00 construction uses the P2 M Ground Theory Heights  Heights Sheet Area Compare of Real finsum le tsum bbcf4165ad00 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSheetAreaCompare.lean#L46-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSheetAreaCompare.lean#L46-L52

import Mathlib
import Definitions.hex_61.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetAreaCompare
import Definitions.hex_ea.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetImageArea
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_b9.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PProjectionFormula
import Definitions.hex_e4.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_IsAddHaarMeasureHausdorffMeasureEuclideanSpaceCo
import Definitions.hex_51.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetAreaCompare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.SheetAreaCompare
variable {n d : ℕ}

theorem P2M_GroundTheory_Heights__Heights_SheetAreaCompare_ofReal_finsum_le_tsum_bbcf4165ad00 {α : Type*} (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ENNReal.ofReal (∑ᶠ a, f a) ≤ ∑' a, ENNReal.ofReal (f a) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SheetAreaCompare».«ofReal_finsum_le_tsum» := P2M_GroundTheory_Heights__Heights_SheetAreaCompare_ofReal_finsum_le_tsum_bbcf4165ad00
