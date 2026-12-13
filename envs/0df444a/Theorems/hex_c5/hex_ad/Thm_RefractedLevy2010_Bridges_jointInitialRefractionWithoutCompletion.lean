-- Prove2me | Theorems.hex_c5.hex_ad.Thm_RefractedLevy2010_Bridges_jointInitialRefractionWithoutCompletion
-- name    : RefractedLevy2010.Bridges.jointInitialRefractionWithoutCompletion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:44:03.856108+00:00
-- url     : https://prove2.me/theorems/c5ad1734-7516-53a8-84e5-c00cc8d61f36
-- title:
--   Joint refraction solutions in every initial state without completion
-- statement:
--   Extend from rational initial states using pathwise monotonicity and the one-Lipschitz initial-state estimate.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory ProbabilityTheory Filter Set RefractedLevy2010 AvramDividend.Classical
open scoped NNReal Topology ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.jointInitialRefractionWithoutCompletion {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b : ℝ) (hδ : 0 ≤ δ)
    (hR : ∀ q : ℚ, ∃ U : ℝ≥0 → Ω → ℝ, Regular U ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, U t ω = (q : ℝ)+X.X t ω -
        δ*(∫ s in (0 : ℝ)..(t : ℝ), if b < U s.toNNReal ω then (1 : ℝ) else 0))) :
    ∃ U : ℝ → ℝ≥0 → Ω → ℝ, Measurable (fun p : ℝ × ℝ≥0 × Ω => U p.1 p.2.1 p.2.2) ∧
      (∀ᵐ ω ∂P, ∀ (x : ℝ) (t : ℝ≥0), U x t ω = x+X.X t ω -
        δ*(∫ y in (0 : ℝ)..(t : ℝ), if b < U x y.toNNReal ω then (1 : ℝ) else 0))  := by sorry
