-- Prove2me | Theorems.hex_5e.hex_2a.Thm_GaussianSobolev_cutoff_gradient_error_bound
-- name    : GaussianSobolev.cutoff_gradient_error_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:11:21.980415+00:00
-- url     : https://prove2.me/theorems/5e2a8931-fcf9-5813-a5c5-a81b1ca16909
-- title:
--   Gaussian Sobolev: cutoff gradient error bound
-- statement:
--   The gradient error term from (1-χ_R)·∇f converges to 0 as R → ∞.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Cutoff.lean#L340-L479
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Cutoff.lean#L340-L479

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}

theorem GaussianSobolev.cutoff_gradient_error_bound (f : E n → ℝ)
    (hf_grad : MemLp (fun x => fderiv ℝ f x) 2 (stdGaussianE n)) :
    Filter.Tendsto (fun R =>
        eLpNorm (fun x => (1 - smoothCutoffR R x) • fderiv ℝ f x) 2 (stdGaussianE n))
      Filter.atTop (nhds 0) := by sorry
