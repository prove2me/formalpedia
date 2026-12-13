-- Prove2me | Theorems.hex_97.hex_2e.Thm_RefractedLevy2010_Bridges_pureGaussianMarginalProduct
-- name    : RefractedLevy2010.Bridges.pureGaussianMarginalProduct
-- status  : Open
-- author  : @WillR
-- created : 2026-12-13T11:26:09.623865+00:00
-- url     : https://prove2.me/theorems/972e74f4-4d66-5f30-8f41-9e9fc5c931bf
-- title:
--   Gaussian and pure-jump product law for a Lévy triplet marginal
-- statement:
--   Take the canonical zero-Gaussian Lévy marginal of the same drift and jumps. Its independent Gaussian convolution has the exact specified characteristic exponent.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Mathlib.Probability.Distributions.Gaussian.Real
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

theorem RefractedLevy2010.Bridges.pureGaussianMarginalProduct (T : LevyKhintchineTriple) (t : ℝ≥0) :
    ∃ (μ : Measure ℝ), IsProbabilityMeasure μ ∧
      ∀ ξ : ℝ, charFun ((μ.prod (gaussianReal 0 (t*T.gaussianVariance))).map
        (fun p : ℝ×ℝ => p.1+p.2)) ξ =
        Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent T ξ)  := by sorry
