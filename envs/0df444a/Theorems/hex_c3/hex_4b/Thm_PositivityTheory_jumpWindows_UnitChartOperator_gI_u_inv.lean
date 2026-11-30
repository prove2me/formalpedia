-- Prove2me | Theorems.hex_c3.hex_4b.Thm_PositivityTheory_jumpWindows_UnitChartOperator_gI_u_inv
-- name    : PositivityTheory.jumpWindows.UnitChartOperator.gI_u_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:30:30.959693+00:00
-- url     : https://prove2.me/theorems/c34b2eea-8037-5a82-8f23-b39bfe99e088
-- title:
--   Unit Chart Operator: g I u inv
-- statement:
--   The Unit Chart Operator construction uses the g I u inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L87-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L87-L89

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
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {ι : Type} [Fintype ι] {a : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {ρ : GL (Fin a) (ι → ℂ) →* (X →L[ℂ] X)}

theorem PositivityTheory.jumpWindows.UnitChartOperator.gI_u_inv {u : V → GL (Fin a) (ι → ℂ)} {L : V →L[ℝ] LieI ι a}
    (hu' : ∀ y, (u y)⁻¹.val = 1 - Matrix.of (L y)) (y : V) : gI (u y)⁻¹ = oneI ι a - L y := by sorry
