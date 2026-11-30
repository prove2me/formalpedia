-- Prove2me | Theorems.hex_cb.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_SheetAreaCompare_exists_lintegral_volume_eq_e166bb9481d1
-- name    : P2M_GroundTheory_Heights__Heights_SheetAreaCompare_exists_lintegral_volume_eq_e166bb9481d1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:20:35.396331+00:00
-- url     : https://prove2.me/theorems/cbf10c11-4825-56af-b5fa-a17de3963166
-- title:
--   P2 M Ground Theory Heights  Heights Sheet Area Compare exists lintegral volume eq e166bb9481d1: P2 M Ground Theory Heights  Heights Sheet Area Compare exists lintegral volume eq e166bb9481d1
-- statement:
--   The P2 M Ground Theory Heights  Heights Sheet Area Compare exists lintegral volume eq e166bb9481d1 construction uses the P2 M Ground Theory Heights  Heights Sheet Area Compare exists lintegral volume eq e166bb9481d1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSheetAreaCompare.lean#L35-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSheetAreaCompare.lean#L35-L44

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

theorem P2M_GroundTheory_Heights__Heights_SheetAreaCompare_exists_lintegral_volume_eq_e166bb9481d1 (d : ℕ) : ∃ c : NNReal, ∀ F : (Fin d → ℂ) → ℝ≥0∞,
    ∫⁻ y, F y = c * ∫⁻ y, F (WithLp.ofLp y)
      ∂(μH[((2 * d : ℕ) : ℝ)] : Measure (EuclideanSpace ℂ (Fin d))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SheetAreaCompare».«exists_lintegral_volume_eq» := P2M_GroundTheory_Heights__Heights_SheetAreaCompare_exists_lintegral_volume_eq_e166bb9481d1
