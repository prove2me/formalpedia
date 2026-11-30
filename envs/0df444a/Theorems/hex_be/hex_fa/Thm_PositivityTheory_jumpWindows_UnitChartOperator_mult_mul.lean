-- Prove2me | Theorems.hex_be.hex_fa.Thm_PositivityTheory_jumpWindows_UnitChartOperator_mult_mul
-- name    : PositivityTheory.jumpWindows.UnitChartOperator.mult_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:27:20.751063+00:00
-- url     : https://prove2.me/theorems/befa2f3b-baf4-5340-b4d3-43fa2b85cf08
-- title:
--   Unit Chart Operator: mult mul
-- statement:
--   The Unit Chart Operator construction uses the mult mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L356-L371
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L356-L371

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_14.hex_06.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_UnitChartOperator
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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

theorem PositivityTheory.jumpWindows.UnitChartOperator.mult_mul {𝒢 : Submodule ℂ (V → X)} {H : V → X} (hH : H ∈ Mult 𝒢) {m : V → ℂ} (hm : PolyG m) :
    (fun y => m y • H y) ∈ Mult 𝒢 := by sorry
