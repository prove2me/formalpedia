-- Prove2me | Theorems.hex_c4.hex_4e.Thm_GaussianSobolevReal_fromE1Fun_toE1Fun
-- name    : GaussianSobolevReal.fromE1Fun_toE1Fun
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:20:16.58895+00:00
-- url     : https://prove2.me/theorems/c44ee942-d436-590e-9249-2e60ad4b707a
-- title:
--   Gaussian Sobolev Real: from E1 Fun to E1 Fun
-- statement:
--   toE1Fun and fromE1Fun are inverses on functions.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L789-L791
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L789-L791

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure

theorem GaussianSobolevReal.fromE1Fun_toE1Fun (f : ℝ → ℝ) : fromE1Fun (toE1Fun f) = f := by sorry
