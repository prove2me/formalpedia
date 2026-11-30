-- Prove2me | Theorems.hex_89.hex_28.Thm_GaussianSobolevReal_exists_smooth_compactSupport_seq_tendsto_real
-- name    : GaussianSobolevReal.exists_smooth_compactSupport_seq_tendsto_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:20:23.311161+00:00
-- url     : https://prove2.me/theorems/8928a18a-ed5c-51d1-8b25-0f74b7b4aaa3
-- title:
--   Gaussian Sobolev Real: exists smooth compact Support seq tendsto real
-- statement:
--   From the density theorem, we can construct a sequence of smooth compactly supported
--       functions converging to any regular f ∈ W^{1,2}(γ) in the 1D Gaussian Sobolev norm.
--
--       This is the 1D specialization of `exists_smooth_compactSupport_seq_tendsto` for
--       functions f : ℝ → ℝ with the standard 1D Gaussian measure.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L823-L859
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L823-L859

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure

theorem GaussianSobolevReal.exists_smooth_compactSupport_seq_tendsto_real (f : ℝ → ℝ)
    (hf : MemW12GaussianReal f (gaussianReal 0 1))
    (hf_diff : Differentiable ℝ f) (hf_grad_cont : Continuous (fun x => fderiv ℝ f x)) :
    ∃ g : ℕ → (ℝ → ℝ),
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (g k)) ∧
      (∀ k, HasCompactSupport (g k)) ∧
      Tendsto (fun k => GaussianSobolevNormSqReal (f - g k) (gaussianReal 0 1)) atTop (nhds 0) := by sorry
