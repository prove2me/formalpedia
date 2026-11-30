-- Prove2me | Theorems.hex_71.hex_0e.Thm_PositivityTheory_jumpWindows_UnitChartOperator_rapidFam_mult
-- name    : PositivityTheory.jumpWindows.UnitChartOperator.rapidFam_mult
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:39:50.093129+00:00
-- url     : https://prove2.me/theorems/710efbba-cff7-5787-bfd1-c0dab74001b4
-- title:
--   Unit Chart Operator: rapid Fam mult
-- statement:
--   The Unit Chart Operator construction uses the rapid Fam mult property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L373-L433
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L373-L433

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

theorem PositivityTheory.jumpWindows.UnitChartOperator.rapidFam_mult {𝒢 : Submodule ℂ (V → X)} (h𝒢 : RapidFam ρ 𝒢) : RapidFam ρ (Mult 𝒢) := by sorry
