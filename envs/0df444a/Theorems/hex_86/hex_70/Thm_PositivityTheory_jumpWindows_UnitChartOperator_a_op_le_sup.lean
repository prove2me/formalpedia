-- Prove2me | Theorems.hex_86.hex_70.Thm_PositivityTheory_jumpWindows_UnitChartOperator_a_op_le_sup
-- name    : PositivityTheory.jumpWindows.UnitChartOperator.a_op_le_sup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:27:25.103223+00:00
-- url     : https://prove2.me/theorems/8670aad8-e4a8-57ff-b895-525267c5c4dc
-- title:
--   Unit Chart Operator: a op le sup
-- statement:
--   The Unit Chart Operator construction uses the a op le sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L137-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L137-L146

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
variable {ι : Type} [Fintype ι] {a : ℕ}
attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing

theorem PositivityTheory.jumpWindows.UnitChartOperator.a_op_le_sup (A : Matrix (Fin a) (Fin a) (ι → ℂ)) :
    ‖A‖ ≤ a * ‖(Matrix.of.symm A : LieI ι a)‖ := by sorry
