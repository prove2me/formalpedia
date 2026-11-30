-- Prove2me | Theorems.hex_af.hex_ee.Thm_GaussianSobolevReal_differentiable_toE1Fun
-- name    : GaussianSobolevReal.differentiable_toE1Fun
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:19:54.873939+00:00
-- url     : https://prove2.me/theorems/afee3e1a-3e3a-5b42-8b6c-d93079f4d2b0
-- title:
--   Gaussian Sobolev Real: differentiable to E1 Fun
-- statement:
--   If f is differentiable on ℝ, then toE1Fun f is differentiable on E 1.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L688-L690
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L688-L690

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure

theorem GaussianSobolevReal.differentiable_toE1Fun (f : ℝ → ℝ) (hf : Differentiable ℝ f) :
    Differentiable ℝ (toE1Fun f) := by sorry
