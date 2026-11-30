-- Prove2me | Theorems.hex_bb.hex_46.Thm_PositivityTheory_jumpWindows_UnitChartOperator_e_crd_apply
-- name    : PositivityTheory.jumpWindows.UnitChartOperator.e_crd_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:32:59.081319+00:00
-- url     : https://prove2.me/theorems/bb468ed8-9b99-541e-8725-fa8ed9d41d22
-- title:
--   Unit Chart Operator: e crd apply
-- statement:
--   The Unit Chart Operator construction uses the e crd apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L464-L465
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L464-L465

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

theorem PositivityTheory.jumpWindows.UnitChartOperator.e_crd_apply (i : Fin (Module.finrank ℝ (LieI ι a))) (Z : LieI ι a) :
    e_crd i Z = (e_b ι a).coord i Z := by sorry

attribute [defeq] PositivityTheory.jumpWindows.UnitChartOperator.e_crd_apply
