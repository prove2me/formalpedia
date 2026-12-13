-- Prove2me | Theorems.hex_7e.hex_18.Thm_RefractedLevy2010_Bridges_avoidanceDrivenExistence
-- name    : RefractedLevy2010.Bridges.avoidanceDrivenExistence
-- status  : Open
-- author  : @WillR
-- created : 2026-12-13T11:09:51.857731+00:00
-- url     : https://prove2.me/theorems/7e18a0a4-6d49-5a9e-bae2-03f759ef7c22
-- title:
--   Strong refraction from pathwise level avoidance of bounded corrections
-- statement:
--   Jointly measurable ramp solutions converge pathwise to an exact solution when every admitted correction preserves zero occupation at the threshold.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.avoidanceDrivenExistence {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ b x : ℝ) (hδ : 0 ≤ δ)
    (hD : ∀ᵐ ω ∂P, ∀ C : ℝ → ℝ, Measurable C →
      (∀ t s : ℝ, 0 ≤ t → t ≤ s → 0 ≤ C s-C t ∧ C s-C t ≤ δ*(s-t)) →
      ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), x + X.X t.toNNReal ω-C t ≠ b) :
    ∃ U : ℝ≥0 → Ω → ℝ, IsSolution X δ b x U  := by sorry
