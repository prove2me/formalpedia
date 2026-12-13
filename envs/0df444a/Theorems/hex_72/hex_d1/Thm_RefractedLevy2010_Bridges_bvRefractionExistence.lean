-- Prove2me | Theorems.hex_72.hex_d1.Thm_RefractedLevy2010_Bridges_bvRefractionExistence
-- name    : RefractedLevy2010.Bridges.bvRefractionExistence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:00:51.884858+00:00
-- url     : https://prove2.me/theorems/72d1b765-8c12-55cf-a1e4-594529788a22
-- title:
--   Strong existence and uniqueness for the bounded-variation branch of refraction
-- statement:
--   The actual driver has almost-everywhere derivative equal to its raw drift, which exceeds the payout rate by hypothesis. Ordered Picard-ramp limits give the solution and pathwise stability proves uniqueness.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology

theorem RefractedLevy2010.Bridges.bvRefractionExistence {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ b x : ℝ) (hδ : RefractedLevy2010.Standing X δ) (hBV : X.BoundedVariation) :
    ∃ U : ℝ≥0 → Ω → ℝ, IsSolution X δ b x U ∧
      ∀ V : ℝ≥0 → Ω → ℝ, IsSolution X δ b x V →
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, U t ω = V t ω  := by sorry
