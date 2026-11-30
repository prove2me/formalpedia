-- Prove2me | Theorems.hex_ca.hex_9c.Thm_GaussianSobolevReal_memW12Gaussian_toE1Fun
-- name    : GaussianSobolevReal.memW12Gaussian_toE1Fun
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:19:52.83714+00:00
-- url     : https://prove2.me/theorems/ca9c5ac1-fdee-5d9d-863b-ed9afe308950
-- title:
--   Gaussian Sobolev Real: mem W12 Gaussian to E1 Fun
-- statement:
--   If f ∈ W^{1,2}(gaussianReal 0 1) on ℝ, then toE1Fun f ∈ W^{1,2}(stdGaussianE 1) on E 1.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L638-L683
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L638-L683

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure

theorem GaussianSobolevReal.memW12Gaussian_toE1Fun (f : ℝ → ℝ) (hf : MemW12GaussianReal f (gaussianReal 0 1))
    (hf_diff : Differentiable ℝ f) :
    GaussianSobolev.MemW12Gaussian 1 (toE1Fun f) (stdGaussianE 1) := by sorry
