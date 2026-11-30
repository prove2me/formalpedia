-- Prove2me | Theorems.hex_b9.hex_3d.Thm_GaussianSobolevReal_smoothCutoffRReal_eq_zero_of_abs_ge
-- name    : GaussianSobolevReal.smoothCutoffRReal_eq_zero_of_abs_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:19:32.893134+00:00
-- url     : https://prove2.me/theorems/b93dc293-316d-5167-aa1c-1a4a2120d0f2
-- title:
--   Gaussian Sobolev Real: smooth Cutoff RReal eq zero of abs ge
-- statement:
--   The Gaussian Sobolev Real construction uses the smooth Cutoff RReal eq zero of abs ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L394-L400
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L394-L400

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure

theorem GaussianSobolevReal.smoothCutoffRReal_eq_zero_of_abs_ge {R : ℝ} (hR : 0 < R) {x : ℝ}
    (hx : 2 * R ≤ |x|) : smoothCutoffRReal R x = 0 := by sorry
