-- Prove2me | Theorems.hex_88.hex_9e.Thm_GaussianSobolev_gradient_L2_convergence_gaussian
-- name    : GaussianSobolev.gradient_L2_convergence_gaussian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:19:07.511952+00:00
-- url     : https://prove2.me/theorems/889ec093-5578-5d07-8280-564204fb0df9
-- title:
--   Gaussian Sobolev: gradient L2 convergence gaussian
-- statement:
--   Gradient of mollification converges in L²(γ) for C¹ functions with compact support.
--
--       **Key insight**: Uses ∇(f ⋆ ρ_ε) = (∇f) ⋆ ρ_ε (derivative-convolution commutation) and
--       finite-dimensional compactness of the unit sphere to get uniform convergence in v.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean#L1064-L1300
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean#L1064-L1300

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

theorem GaussianSobolev.gradient_L2_convergence_gaussian {g : E n → ℝ} {R : ℝ} (hR : 0 < R)
    (hg_diff : Differentiable ℝ g)
    (hg_grad_cont : Continuous (fun x => fderiv ℝ g x))
    (hg_supp : tsupport g ⊆ Metric.closedBall 0 (2 * R)) :
    Filter.Tendsto (fun ε => eLpNorm (fun x => ‖fderiv ℝ (mollify ε g) x - fderiv ℝ g x‖) 2 (stdGaussianE n))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by sorry
