-- Prove2me | Theorems.hex_9f.hex_65.Thm_GaussianSobolev_cutoff_product_continuous
-- name    : GaussianSobolev.cutoff_product_continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:34:50.045184+00:00
-- url     : https://prove2.me/theorems/9f65f65c-a8db-5390-a82e-a398ee21cf2d
-- title:
--   Gaussian Sobolev: cutoff product continuous
-- statement:
--   Helper: f * smoothCutoffR R is continuous if f is continuous.
--       Uses the fact that smoothCutoffR is smooth hence continuous.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean#L976-L979
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean#L976-L979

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

theorem GaussianSobolev.cutoff_product_continuous {f : E n → ℝ} {R : ℝ} (hR : 0 < R)
    (hf_cont : Continuous f) : Continuous (f * smoothCutoffR R) := by sorry
