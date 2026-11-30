-- Prove2me | Theorems.hex_d0.hex_22.Thm_PositivityTheory_jumpWindows_UnitChartOperator_e_rap_weight
-- name    : PositivityTheory.jumpWindows.UnitChartOperator.e_rap_weight
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:27:18.155347+00:00
-- url     : https://prove2.me/theorems/d0227f57-7b97-50e6-8984-4fb94275b736
-- title:
--   Unit Chart Operator: e rap weight
-- statement:
--   The Unit Chart Operator construction uses the e rap weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L503-L510
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L503-L510

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_14.hex_06.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_UnitChartOperator
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.UnitChartOperator
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {ι : Type} [Fintype ι] {a : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {V : Type}
variable [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem PositivityTheory.jumpWindows.UnitChartOperator.e_rap_weight {E : Type} [NormedAddCommGroup E] {f : V → E} (hf : Rap f) (k : ℕ) :
    Rap (fun y => (1 + ‖y‖) ^ k * ‖f y‖) := by sorry
