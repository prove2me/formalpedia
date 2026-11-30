-- Prove2me | Theorems.hex_9d.hex_d0.Thm_GaussianSobolev_cutoff_product_hasCompactSupport
-- name    : GaussianSobolev.cutoff_product_hasCompactSupport
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:18:58.746812+00:00
-- url     : https://prove2.me/theorems/9dd0b5a7-905d-587b-b943-a4afb5ebad70
-- title:
--   Gaussian Sobolev: cutoff product has Compact Support
-- statement:
--   Helper: f * smoothCutoffR R has compact support contained in closedBall 0 (2R).
--       This gives HasCompactSupport.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean#L1021-L1025
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean#L1021-L1025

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

theorem GaussianSobolev.cutoff_product_hasCompactSupport {f : E n → ℝ} {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (f * smoothCutoffR R) := by sorry
