-- Prove2me | Theorems.hex_7e.hex_1d.Thm_GaussianSobolev_cutoff_product_fderiv_continuous
-- name    : GaussianSobolev.cutoff_product_fderiv_continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:15:05.856475+00:00
-- url     : https://prove2.me/theorems/7e1dc558-018f-59ef-b46c-0db336378dd3
-- title:
--   Gaussian Sobolev: cutoff product fderiv continuous
-- statement:
--   Helper: The gradient of f * smoothCutoffR R is continuous if f has continuous gradient
--       and f is differentiable.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean#L989-L1008
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean#L989-L1008

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology Convolution Pointwise
open GaussianSobolev
variable {n : ℕ}

theorem GaussianSobolev.cutoff_product_fderiv_continuous {f : E n → ℝ} {R : ℝ} (hR : 0 < R)
    (hf_diff : Differentiable ℝ f)
    (hf_grad_cont : Continuous (fun x => fderiv ℝ f x)) :
    Continuous (fun x => fderiv ℝ (f * smoothCutoffR R) x) := by sorry
