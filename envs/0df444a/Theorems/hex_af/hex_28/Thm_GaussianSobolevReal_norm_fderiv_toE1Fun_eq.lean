-- Prove2me | Theorems.hex_af.hex_28.Thm_GaussianSobolevReal_norm_fderiv_toE1Fun_eq
-- name    : GaussianSobolevReal.norm_fderiv_toE1Fun_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:48:38.128077+00:00
-- url     : https://prove2.me/theorems/af28c556-4418-5336-8128-85c0ab0066e2
-- title:
--   Gaussian Sobolev Real: norm fderiv to E1 Fun eq
-- statement:
--   The norm of fderiv of toE1Fun equals the norm of fderiv of f (both are 1D).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L625-L633
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L625-L633

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure

theorem GaussianSobolevReal.norm_fderiv_toE1Fun_eq (f : ℝ → ℝ) (hf_diff : Differentiable ℝ f) (x : GaussianSobolev.E 1) :
    ‖fderiv ℝ (toE1Fun f) x‖ = ‖fderiv ℝ f (equivE1Real x)‖ := by sorry
