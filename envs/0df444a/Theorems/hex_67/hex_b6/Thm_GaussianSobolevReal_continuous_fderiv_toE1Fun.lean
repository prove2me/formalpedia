-- Prove2me | Theorems.hex_67.hex_b6.Thm_GaussianSobolevReal_continuous_fderiv_toE1Fun
-- name    : GaussianSobolevReal.continuous_fderiv_toE1Fun
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:20:00.497411+00:00
-- url     : https://prove2.me/theorems/67b6a861-8981-5b9d-918e-7415c216d804
-- title:
--   Gaussian Sobolev Real: continuous fderiv to E1 Fun
-- statement:
--   If f has continuous fderiv on ℝ, then toE1Fun f has continuous fderiv on E 1.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L693-L709
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L693-L709

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure

theorem GaussianSobolevReal.continuous_fderiv_toE1Fun (f : ℝ → ℝ) (hf_diff : Differentiable ℝ f)
    (hf_cont : Continuous (fun x => fderiv ℝ f x)) :
    Continuous (fun x => fderiv ℝ (toE1Fun f) x) := by sorry
