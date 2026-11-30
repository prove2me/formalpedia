-- Prove2me | Theorems.hex_75.hex_4a.Thm_GaussianSobolev_cutoff_gradient_extra_term
-- name    : GaussianSobolev.cutoff_gradient_extra_term
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:11:21.890705+00:00
-- url     : https://prove2.me/theorems/754a268a-52f6-5313-a8d1-f43d272ed1bd
-- title:
--   Gaussian Sobolev: cutoff gradient extra term
-- statement:
--   The extra gradient term f·∇χ_R converges to 0 as R → ∞.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Cutoff.lean#L482-L633
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Cutoff.lean#L482-L633

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}

theorem GaussianSobolev.cutoff_gradient_extra_term (f : E n → ℝ) (hf : MemLp f 2 (stdGaussianE n)) :
    Filter.Tendsto (fun R =>
        eLpNorm (fun x => f x • fderiv ℝ (smoothCutoffR R) x) 2 (stdGaussianE n))
      Filter.atTop (nhds 0) := by sorry
