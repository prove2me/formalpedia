-- Prove2me | Theorems.hex_4b.hex_49.Thm_GaussianSobolev_gaussianSobolevNormSq_add_le_of_diff
-- name    : GaussianSobolev.gaussianSobolevNormSq_add_le_of_diff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:19:21.933871+00:00
-- url     : https://prove2.me/theorems/4b49e1c1-b891-5d55-9dcb-8e8580ff6ece
-- title:
--   Gaussian Sobolev: gaussian Sobolev Norm Sq add le of diff
-- statement:
--   Triangle inequality for GaussianSobolevNormSq for differentiable functions
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L90-L141
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L90-L141

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}

theorem GaussianSobolev.gaussianSobolevNormSq_add_le_of_diff (f g : E n → ℝ) (γ : Measure (E n))
    (hf : AEStronglyMeasurable f γ) (hg : AEStronglyMeasurable g γ)
    (hf_diff : Differentiable ℝ f) (hg_diff : Differentiable ℝ g)
    (hf_cont : Continuous (fun x => fderiv ℝ f x))
    (hg_cont : Continuous (fun x => fderiv ℝ g x)) :
    GaussianSobolevNormSq n (f + g) γ ≤
      2 * GaussianSobolevNormSq n f γ + 2 * GaussianSobolevNormSq n g γ := by sorry
