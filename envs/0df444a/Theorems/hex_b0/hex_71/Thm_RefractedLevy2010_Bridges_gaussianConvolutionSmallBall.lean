-- Prove2me | Theorems.hex_b0.hex_71.Thm_RefractedLevy2010_Bridges_gaussianConvolutionSmallBall
-- name    : RefractedLevy2010.Bridges.gaussianConvolutionSmallBall
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:06:40.818302+00:00
-- url     : https://prove2.me/theorems/b07198f4-849e-5c31-bdbf-87cd765851a0
-- title:
--   Uniform small-ball bound for Gaussian convolution
-- statement:
--   Condition on the other summand and bound the shifted Gaussian interval by its length times the maximum Gaussian density.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

theorem RefractedLevy2010.Bridges.gaussianConvolutionSmallBall (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ≥0) (hv : 0 < v)
    (a : ℝ) (ha : 0 ≤ a) :
    ((μ.prod (gaussianReal 0 v)).map (fun p : ℝ × ℝ => p.1+p.2)) {y | |y| ≤ a} ≤
      ENNReal.ofReal (2*a*(Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹)  := by sorry
