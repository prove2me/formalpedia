-- Prove2me | Theorems.hex_a0.hex_e7.Thm_PositivityTheory_jumpWindows_UnitChartOperator_e_rmul_norm
-- name    : PositivityTheory.jumpWindows.UnitChartOperator.e_rmul_norm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:27:19.704963+00:00
-- url     : https://prove2.me/theorems/a0e7045b-8a06-5100-903c-a7e7e0d98897
-- title:
--   Unit Chart Operator: e rmul norm
-- statement:
--   The Unit Chart Operator construction uses the e rmul norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L523-L526
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L523-L526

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
  {ρ : GL (Fin a) (ι → ℂ) →* (X →L[ℂ] X)} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem PositivityTheory.jumpWindows.UnitChartOperator.e_rmul_norm {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ M N : LieI ι a, ‖mulI M N‖ ≤ K * ‖M‖ * ‖N‖)
    (P : LieI ι a) : ‖rmul P‖ ≤ K * ‖P‖ := by sorry
