-- Prove2me | Theorems.hex_5e.hex_49.Thm_GaussianSobolev_mollify_smooth
-- name    : GaussianSobolev.mollify_smooth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:14:32.809815+00:00
-- url     : https://prove2.me/theorems/5e4931fe-09f6-5d30-be04-4f57707abc02
-- title:
--   Gaussian Sobolev: mollify smooth
-- statement:
--   Mollification of a locally integrable function with a smooth compactly supported
--       mollifier is smooth (C^∞).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean#L72-L79
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean#L72-L79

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

theorem GaussianSobolev.mollify_smooth {n : ℕ} {g : E n → ℝ} (_hg : HasCompactSupport g)
    (hg_int : LocallyIntegrable g volume) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (mollify ε g) := by sorry
