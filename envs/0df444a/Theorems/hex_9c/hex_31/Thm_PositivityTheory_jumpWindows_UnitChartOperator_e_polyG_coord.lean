-- Prove2me | Theorems.hex_9c.hex_31.Thm_PositivityTheory_jumpWindows_UnitChartOperator_e_polyG_coord
-- name    : PositivityTheory.jumpWindows.UnitChartOperator.e_polyG_coord
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:27:23.302067+00:00
-- url     : https://prove2.me/theorems/9c319754-1512-5229-a34d-eeeee2335a23
-- title:
--   Unit Chart Operator: e poly G coord
-- statement:
--   The Unit Chart Operator construction uses the e poly G coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L538-L569
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L538-L569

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

theorem PositivityTheory.jumpWindows.UnitChartOperator.e_polyG_coord {u : V → GL (Fin a) (ι → ℂ)} {L : V →L[ℝ] LieI ι a}
    (hu : ∀ y, (u y).val = 1 + Matrix.of (L y)) (hu' : ∀ y, (u y)⁻¹.val = 1 - Matrix.of (L y))
    (Z : LieI ι a) (i : Fin (Module.finrank ℝ (LieI ι a))) :
    PolyG (fun y => (((e_b ι a).coord i (mulI (gI (u y)⁻¹) (mulI Z (gI (u y)))) : ℝ) : ℂ)) := by sorry
