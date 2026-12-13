-- Prove2me | Theorems.hex_bc.hex_e9.Thm_RefractedLevy2010_Bridges_gaussianRefractionNonconcentration
-- name    : RefractedLevy2010.Bridges.gaussianRefractionNonconcentration
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:30:08.981685+00:00
-- url     : https://prove2.me/theorems/bce915c3-aa34-595e-9f4d-461d297d8efe
-- title:
--   Gaussian increments cannot concentrate at the shrinking bounded-drift scale
-- statement:
--   The exact positive Gaussian variance forces high-frequency characteristic amplitude to vanish, contradicting positive cosine expectation under concentration.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory ProbabilityTheory Set Filter Complex AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.gaussianRefractionNonconcentration
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (δ : ℝ) (hδ : Standing X δ)
    (hgaussian : 0 < X.σ)
    : ¬ Tendsto (fun h : ℝ => P {ω | |X.X h.toNNReal ω| ≤ δ*h})
      (𝓝[>] 0) (𝓝 1)  := by sorry
