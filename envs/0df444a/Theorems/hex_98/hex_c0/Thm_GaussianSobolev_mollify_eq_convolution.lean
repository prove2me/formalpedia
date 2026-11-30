-- Prove2me | Theorems.hex_98.hex_c0.Thm_GaussianSobolev_mollify_eq_convolution
-- name    : GaussianSobolev.mollify_eq_convolution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:14:29.015259+00:00
-- url     : https://prove2.me/theorems/98c0b084-b91d-55fb-991b-e46558acffd7
-- title:
--   Gaussian Sobolev: mollify eq convolution
-- statement:
--   Our mollify definition equals Mathlib's convolution with swapped arguments.
--       mollify ε f x = ∫ y, f(x-y) * ρ_ε(y)
--                     = ∫ t, f(t) * ρ_ε(x-t)   [with t = x - y]
--                     = (f ⋆ ρ_ε)(x)          [Mathlib convolution]
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean#L50-L66
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean#L50-L66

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

theorem GaussianSobolev.mollify_eq_convolution {n : ℕ} {ε : ℝ} (f : E n → ℝ) :
    mollify ε f = f ⋆[mulLR, volume] (stdMollifierPi n ε) := by sorry
