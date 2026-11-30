-- Prove2me | Theorems.hex_53.hex_2e.Thm_GaussianSobolev_fderiv_mollify_eq_mollify_fderiv_apply
-- name    : GaussianSobolev.fderiv_mollify_eq_mollify_fderiv_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:19:02.003765+00:00
-- url     : https://prove2.me/theorems/532ebbf0-f90c-5295-98d4-21515d191721
-- title:
--   Gaussian Sobolev: fderiv mollify eq mollify fderiv apply
-- statement:
--   The derivative-convolution commutation lemma for our mollification.
--       For C¹ functions g with compact support, fderiv (mollify ε g) = mollify ε (fderiv g)
--       in the appropriate sense.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean#L1030-L1058
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean#L1030-L1058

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

theorem GaussianSobolev.fderiv_mollify_eq_mollify_fderiv_apply {g : E n → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hg_c1 : ContDiff ℝ 1 g) (hg_supp : HasCompactSupport g) (x : E n) (v : E n) :
    fderiv ℝ (mollify ε g) x v = mollify ε (fun y => fderiv ℝ g y v) x := by sorry
