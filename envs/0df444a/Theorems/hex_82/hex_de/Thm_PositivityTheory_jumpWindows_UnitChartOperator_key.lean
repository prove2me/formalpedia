-- Prove2me | Theorems.hex_82.hex_de.Thm_PositivityTheory_jumpWindows_UnitChartOperator_key
-- name    : PositivityTheory.jumpWindows.UnitChartOperator.key
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:27:22.053493+00:00
-- url     : https://prove2.me/theorems/82dea6f2-6164-5cb1-9867-3e93a95a7903
-- title:
--   Unit Chart Operator: key
-- statement:
--   The Unit Chart Operator construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L571-L698
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/UnitChartOperator.lean#L571-L698

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_14.hex_06.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_UnitChartOperator
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key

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

theorem PositivityTheory.jumpWindows.UnitChartOperator.key [CompleteSpace X] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V)
    [μ.IsAddHaarMeasure] (hρ : PolyBd ρ) {u : V → GL (Fin a) (ι → ℂ)} {L : V →L[ℝ] LieI ι a}
    (hu : ∀ y, (u y).val = 1 + Matrix.of (L y)) (hu' : ∀ y, (u y)⁻¹.val = 1 - Matrix.of (L y))
    {𝒢 : Submodule ℂ (V → X)} (h𝒢 : RapidFam ρ 𝒢)
    (hmul : ∀ H ∈ 𝒢, ∀ m : V → ℂ, PolyG m → (fun y => m y • H y) ∈ 𝒢) {H : V → X} (hH : H ∈ 𝒢) :
    ∃ Dv : LieI ι a →L[ℝ] X, HasFDerivAt (orb ρ (∫ y, ρ (u y) (H y) ∂μ)) Dv (oneI ι a) ∧
      ∀ Z, ∃ H' ∈ 𝒢, Dv Z = ∫ y, ρ (u y) (H' y) ∂μ := by sorry
