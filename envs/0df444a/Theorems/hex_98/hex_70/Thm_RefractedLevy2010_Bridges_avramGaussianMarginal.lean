-- Prove2me | Theorems.hex_98.hex_70.Thm_RefractedLevy2010_Bridges_avramGaussianMarginal
-- name    : RefractedLevy2010.Bridges.avramGaussianMarginal
-- status  : Open
-- author  : @WillR
-- created : 2026-12-13T11:06:44.54486+00:00
-- url     : https://prove2.me/theorems/9870d590-93b9-5b5d-987c-df6b1b2e59d9
-- title:
--   Actual positive-Gaussian Lévy marginals split as Gaussian convolution
-- statement:
--   Retain the actual marginal laws in a canonical path record. Match Gaussian coefficients by Laplace exponent asymptotics, then use the characteristic-function Gaussian split.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Mathlib.Probability.Distributions.Gaussian.Real
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology

theorem RefractedLevy2010.Bridges.avramGaussianMarginal {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (θ : ℝ) (hθ : 0 ≤ θ) (hθp : 0 < X.ψ θ) (hσ : 0 < X.σ) :
    ∃ v : ℝ≥0, 0 < v ∧ ∀ t : ℝ≥0, ∃ (μ : Measure ℝ), IsProbabilityMeasure μ ∧
      P.map (X.X t) = (μ.prod (gaussianReal 0 (t*v))).map (fun p : ℝ×ℝ => p.1+p.2)  := by sorry
