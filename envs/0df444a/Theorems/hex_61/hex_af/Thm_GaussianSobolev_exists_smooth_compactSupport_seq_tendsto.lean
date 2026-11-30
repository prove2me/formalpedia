-- Prove2me | Theorems.hex_61.hex_af.Thm_GaussianSobolev_exists_smooth_compactSupport_seq_tendsto
-- name    : GaussianSobolev.exists_smooth_compactSupport_seq_tendsto
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:19:29.334893+00:00
-- url     : https://prove2.me/theorems/61afedd1-ffa2-5f51-8add-ec944e2a3f48
-- title:
--   Gaussian Sobolev: exists smooth compact Support seq tendsto
-- statement:
--   From the density theorem, we can construct a sequence of smooth compactly supported
--       functions converging to any regular f ∈ W^{1,2}(γ) in the Gaussian Sobolev norm.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L331-L360
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L331-L360

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}

theorem GaussianSobolev.exists_smooth_compactSupport_seq_tendsto (f : E n → ℝ)
    (hf : MemW12Gaussian n f (stdGaussianE n))
    (hf_diff : Differentiable ℝ f) (hf_grad_cont : Continuous (fun x => fderiv ℝ f x)) :
    ∃ g : ℕ → (E n → ℝ),
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (g k)) ∧
      (∀ k, HasCompactSupport (g k)) ∧
      Tendsto (fun k => GaussianSobolevNormSq n (f - g k) (stdGaussianE n)) atTop (nhds 0) := by sorry
