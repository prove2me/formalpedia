-- Prove2me | Theorems.hex_78.hex_da.Thm_PositivityTheory_jumpWindows_UnitChartOperator_lmul_apply
-- name    : PositivityTheory.jumpWindows.UnitChartOperator.lmul_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:32:56.962123+00:00
-- url     : https://prove2.me/theorems/78da12d5-405f-5424-9172-07be89cf6f94
-- title:
--   Unit Chart Operator: lmul apply
-- statement:
--   The Unit Chart Operator construction uses the lmul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L49-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L49-L49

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

theorem PositivityTheory.jumpWindows.UnitChartOperator.lmul_apply (M N : LieI ι a) : lmul M N = mulI M N := by sorry

attribute [defeq] PositivityTheory.jumpWindows.UnitChartOperator.lmul_apply
