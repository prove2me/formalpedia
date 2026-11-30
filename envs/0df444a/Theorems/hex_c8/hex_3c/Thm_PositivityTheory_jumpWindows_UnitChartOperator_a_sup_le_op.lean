-- Prove2me | Theorems.hex_c8.hex_3c.Thm_PositivityTheory_jumpWindows_UnitChartOperator_a_sup_le_op
-- name    : PositivityTheory.jumpWindows.UnitChartOperator.a_sup_le_op
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:27:31.044227+00:00
-- url     : https://prove2.me/theorems/c83cc353-d7c2-570e-ac09-d90525e086ae
-- title:
--   Unit Chart Operator: a sup le op
-- statement:
--   The Unit Chart Operator construction uses the a sup le op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L125-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L125-L135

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

theorem PositivityTheory.jumpWindows.UnitChartOperator.a_sup_le_op (A : Matrix (Fin a) (Fin a) (ι → ℂ)) :
    ‖(Matrix.of.symm A : LieI ι a)‖ ≤ ‖A‖ := by sorry
