-- Prove2me | Theorems.hex_7c.hex_92.Thm_GaussianSobolevReal_smoothCutoffRReal_eq_one_of_abs_le
-- name    : GaussianSobolevReal.smoothCutoffRReal_eq_one_of_abs_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:19:29.668111+00:00
-- url     : https://prove2.me/theorems/7c928fc1-ea86-58cb-b622-dada380ea800
-- title:
--   Gaussian Sobolev Real: smooth Cutoff RReal eq one of abs le
-- statement:
--   The Gaussian Sobolev Real construction uses the smooth Cutoff RReal eq one of abs le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L387-L392
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L387-L392

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure

theorem GaussianSobolevReal.smoothCutoffRReal_eq_one_of_abs_le {R : ℝ} (hR : 0 < R) {x : ℝ}
    (hx : |x| ≤ R) : smoothCutoffRReal R x = 1 := by sorry
