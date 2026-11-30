-- Prove2me | Theorems.hex_7b.hex_c7.Thm_GaussianSobolev_gaussianSobolevNormSq_sub_comm
-- name    : GaussianSobolev.gaussianSobolevNormSq_sub_comm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:19:20.328726+00:00
-- url     : https://prove2.me/theorems/7bc79ceb-187a-58a2-9f9f-bb7227f2acac
-- title:
--   Gaussian Sobolev: gaussian Sobolev Norm Sq sub comm
-- statement:
--   GaussianSobolevNormSq is symmetric under swapping: ||a - b||² = ||b - a||²
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L54-L60
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L54-L60

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}

theorem GaussianSobolev.gaussianSobolevNormSq_sub_comm (f g : E n → ℝ) (γ : Measure (E n)) :
    GaussianSobolevNormSq n (f - g) γ = GaussianSobolevNormSq n (g - f) γ := by sorry
