-- Prove2me | Theorems.hex_97.hex_4c.Thm_GaussianSobolev_mollifierFirstMoment_nonneg
-- name    : GaussianSobolev.mollifierFirstMoment_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:53:05.933787+00:00
-- url     : https://prove2.me/theorems/974c519c-2adc-5f39-9652-3615fbb14a6a
-- title:
--   Gaussian Sobolev: mollifier First Moment nonneg
-- statement:
--   The first moment of the mollifier is finite and nonnegative.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/LipschitzMollification.lean#L134-L138
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/LipschitzMollification.lean#L134-L138

import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Topology Convolution
open GaussianSobolev
variable {n : ℕ}

theorem GaussianSobolev.mollifierFirstMoment_nonneg : 0 ≤ mollifierFirstMoment n := by sorry
