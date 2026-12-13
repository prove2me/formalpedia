-- Prove2me | Theorems.hex_c3.hex_a0.Thm_RefractedLevy2010_Bridges_gaussianIncrementSmallBalls
-- name    : RefractedLevy2010.Bridges.gaussianIncrementSmallBalls
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:06:44.417821+00:00
-- url     : https://prove2.me/theorems/c3a0fd26-a484-587d-ab5e-db6897d75886
-- title:
--   Positive-Gaussian stationary increments have vanishing linear-scale small-ball probabilities
-- statement:
--   For an interval of length proportional to elapsed time, the Gaussian density bound grows only as the inverse square root of time.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Distributions.Gaussian.Real

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology

theorem RefractedLevy2010.Bridges.gaussianIncrementSmallBalls {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (v : ℝ≥0) (hv : 0 < v)
    (hLaw : ∀ t : ℝ≥0, ∃ (μ : Measure ℝ), IsProbabilityMeasure μ ∧
       P.map (X.X t) = (μ.prod (gaussianReal 0 (t*v))).map (fun p : ℝ×ℝ => p.1+p.2))
    (δ : ℝ) (hδ : 0 ≤ δ) (x t : ℝ) (ht : 0 < t) :
    Tendsto (fun h : ℝ => P {ω | |(x+X.X (t+h).toNNReal ω)-(x+X.X t.toNNReal ω)| ≤ δ*h})
      (𝓝[>] (0 : ℝ)) (𝓝 0)  := by sorry
