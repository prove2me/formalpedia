-- Prove2me | Theorems.hex_55.hex_bb.Thm_PositivityTheory_jumpWindows_UnitChartOperator_e_Dy_eq
-- name    : PositivityTheory.jumpWindows.UnitChartOperator.e_Dy_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:27:32.733077+00:00
-- url     : https://prove2.me/theorems/55bb05bc-c391-5c8a-98d0-cd95b58d6712
-- title:
--   Unit Chart Operator: e Dy eq
-- statement:
--   The Unit Chart Operator construction uses the e Dy eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L476-L484
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L476-L484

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

theorem PositivityTheory.jumpWindows.UnitChartOperator.e_Dy_eq (D : LieI ι a → V → X) (y : V) (D' : LieI ι a →L[ℝ] X) (h : ∀ Z, D' Z = D Z y) :
    D' = e_Dy D y := by sorry
