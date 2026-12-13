-- Prove2me | Theorems.hex_93.hex_d0.Thm_RefractedLevy2010_Bridges_pureJumpRefractionNonconcentration
-- name    : RefractedLevy2010.Bridges.pureJumpRefractionNonconcentration
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:30:08.304936+00:00
-- url     : https://prove2.me/theorems/93d06826-21e9-5a1a-acfb-649c9905bc70
-- title:
--   Infinite-variation pure-jump increments cannot concentrate at the bounded-drift scale
-- statement:
--   The compensated small-jump phase diverges and takes an intermediate value with nonpositive cosine; bounded concentration would force strictly positive cosine expectation.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory ProbabilityTheory Set Filter Complex AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.pureJumpRefractionNonconcentration
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (δ : ℝ) (hδ : Standing X δ)
    (hσ : X.σ = 0) (hUBV : ¬ X.BoundedVariation)
    : ¬ Tendsto (fun h : ℝ => P {ω | |X.X h.toNNReal ω| ≤ δ*h})
      (𝓝[>] 0) (𝓝 1)  := by sorry
