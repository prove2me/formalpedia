-- Prove2me | Theorems.hex_bf.hex_5a.Thm_PositivityTheory_jumpWindows_ConjugationOnUnits_good_gen
-- name    : PositivityTheory.jumpWindows.ConjugationOnUnits.good_gen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:27:32.447573+00:00
-- url     : https://prove2.me/theorems/bf5acfc6-ba4f-566a-9f22-18382bbbcb54
-- title:
--   Conjugation On Units: good gen
-- statement:
--   The Conjugation On Units construction uses the good gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/ConjugationOnUnits.lean#L292-L381
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/ConjugationOnUnits.lean#L292-L381

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_11.hex_4a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_ConjugationOnUnits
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
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.ConjugationOnUnits
variable {ι : Type} [Fintype ι] {a : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [CompleteSpace X] (ρ : GL (Fin a) (ι → ℂ) →* (X →L[ℂ] X)) {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V)
  [μ.IsAddHaarMeasure] (β : V →L[ℝ] V →L[ℝ] ℝ)

theorem PositivityTheory.jumpWindows.ConjugationOnUnits.good_gen (hS4 : S4) (hβ : ∀ y, (∀ x, β x y = 0) → y = 0)
    (hD : ∀ v, SmV ρ v → ∃ D : LieI ι a →L[ℝ] X, HasFDerivAt (orb ρ v) D (oneI ι a) ∧ ∀ Z, SmV ρ (D Z))
    {O : Set V} (hO : IsOpen O) {σ τ : V → LieI ι a} (hσ : ContDiffOn ℝ ∞ σ O)
    (hτ : ContDiffOn ℝ ∞ τ O) (hστ : ∀ x ∈ O, Matrix.of (σ x) * Matrix.of (τ x) = 1)
    {𝒢 : Submodule ℂ (V → X)}
    (h𝒢 : ∀ (η : V → ℂ) (w : X), ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ O → SmV ρ w →
      FT μ β (fun x => η x • orb ρ w (σ x)) ∈ 𝒢)
    {η : V → ℂ} {w : X} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηO : tsupport η ⊆ O)
    (hw : SmV ρ w) : Good ρ 𝒢 (FT μ β (fun x => η x • orb ρ w (σ x))) := by sorry
