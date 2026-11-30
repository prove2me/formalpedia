-- Prove2me | Theorems.hex_d6.hex_9a.Thm_PositivityTheory_jumpWindows_UnitChartOperator_e_mulI_cont
-- name    : PositivityTheory.jumpWindows.UnitChartOperator.e_mulI_cont
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:27:23.175949+00:00
-- url     : https://prove2.me/theorems/d69a6604-932d-5a17-9aaf-5847c2a32273
-- title:
--   Unit Chart Operator: e mul I cont
-- statement:
--   The Unit Chart Operator construction uses the e mul I cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L492-L495
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L492-L495

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_14.hex_06.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_UnitChartOperator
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

theorem PositivityTheory.jumpWindows.UnitChartOperator.e_mulI_cont : Continuous (fun p : LieI ι a × LieI ι a => mulI p.1 p.2) := by sorry
