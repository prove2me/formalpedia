-- Prove2me | Theorems.hex_4e.hex_45.Thm_PositivityTheory_jumpWindows_UnitChartOperator_rmul_apply
-- name    : PositivityTheory.jumpWindows.UnitChartOperator.rmul_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:32:51.697523+00:00
-- url     : https://prove2.me/theorems/4e452694-ee24-5f9c-a8a6-ef81c44f7e6b
-- title:
--   Unit Chart Operator: rmul apply
-- statement:
--   The Unit Chart Operator construction uses the rmul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L51-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L51-L51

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

theorem PositivityTheory.jumpWindows.UnitChartOperator.rmul_apply (M N : LieI ι a) : rmul M N = mulI N M := by sorry

attribute [defeq] PositivityTheory.jumpWindows.UnitChartOperator.rmul_apply
