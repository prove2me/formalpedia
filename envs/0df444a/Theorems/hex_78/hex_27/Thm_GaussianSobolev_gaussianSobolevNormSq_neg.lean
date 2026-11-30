-- Prove2me | Theorems.hex_78.hex_27.Thm_GaussianSobolev_gaussianSobolevNormSq_neg
-- name    : GaussianSobolev.gaussianSobolevNormSq_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:19:13.920038+00:00
-- url     : https://prove2.me/theorems/78276649-acc2-5197-9b62-4369f30becbd
-- title:
--   Gaussian Sobolev: gaussian Sobolev Norm Sq neg
-- statement:
--   GaussianSobolevNormSq is symmetric under negation: ||−f||² = ||f||²
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L39-L51
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L39-L51

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}

theorem GaussianSobolev.gaussianSobolevNormSq_neg (f : E n → ℝ) (γ : Measure (E n)) :
    GaussianSobolevNormSq n (-f) γ = GaussianSobolevNormSq n f γ := by sorry
