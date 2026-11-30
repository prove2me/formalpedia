-- Prove2me | Theorems.hex_b4.hex_61.Thm_PositivityTheory_jumpWindows_UnitChartOperator_e_Dy_apply
-- name    : PositivityTheory.jumpWindows.UnitChartOperator.e_Dy_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:30:43.656956+00:00
-- url     : https://prove2.me/theorems/b4617d44-b5c6-52c9-92b9-5d01824198ac
-- title:
--   Unit Chart Operator: e Dy apply
-- statement:
--   The Unit Chart Operator construction uses the e Dy apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L472-L474
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L472-L474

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

theorem PositivityTheory.jumpWindows.UnitChartOperator.e_Dy_apply (D : LieI ι a → V → X) (y : V) (W : LieI ι a) :
    e_Dy D y W = ∑ i, ((e_b ι a).coord i W : ℂ) • D (e_b ι a i) y := by sorry
