-- Prove2me | Theorems.hex_95.hex_65.Thm_GaussianSobolevReal_gaussianSobolevNormSq_sub_eq
-- name    : GaussianSobolevReal.gaussianSobolevNormSq_sub_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:20:19.923908+00:00
-- url     : https://prove2.me/theorems/95658b08-6922-5356-8ec8-d51af39886ad
-- title:
--   Gaussian Sobolev Real: gaussian Sobolev Norm Sq sub eq
-- statement:
--   Gaussian Sobolev norm of (f - fromE1Fun g) relates to norm of (toE1Fun f - g).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L800-L814
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L800-L814

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure

theorem GaussianSobolevReal.gaussianSobolevNormSq_sub_eq (f : ℝ → ℝ) (g : GaussianSobolev.E 1 → ℝ)
    (hf_diff : Differentiable ℝ f) (hf_grad_cont : Continuous (fderiv ℝ f))
    (hg_smooth : ContDiff ℝ 1 g) :
    GaussianSobolevNormSqReal (f - fromE1Fun g) (gaussianReal 0 1) =
      GaussianSobolev.GaussianSobolevNormSq 1 (toE1Fun f - g) (stdGaussianE 1) := by sorry
