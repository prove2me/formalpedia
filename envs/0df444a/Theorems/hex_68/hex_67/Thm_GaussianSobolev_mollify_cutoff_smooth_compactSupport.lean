-- Prove2me | Theorems.hex_68.hex_67.Thm_GaussianSobolev_mollify_cutoff_smooth_compactSupport
-- name    : GaussianSobolev.mollify_cutoff_smooth_compactSupport
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:18:56.710047+00:00
-- url     : https://prove2.me/theorems/68679273-56d0-58c0-8ae7-576ee9d00985
-- title:
--   Gaussian Sobolev: mollify cutoff smooth compact Support
-- statement:
--   Combined: mollification of cutoff function has compact support and is smooth.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean#L105-L137
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean#L105-L137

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

theorem GaussianSobolev.mollify_cutoff_smooth_compactSupport (f : E n → ℝ) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hf_int : LocallyIntegrable f volume) :
    ContDiff ℝ (⊤ : ℕ∞) (mollify ε (f * smoothCutoffR R)) ∧
    HasCompactSupport (mollify ε (f * smoothCutoffR R)) := by sorry
