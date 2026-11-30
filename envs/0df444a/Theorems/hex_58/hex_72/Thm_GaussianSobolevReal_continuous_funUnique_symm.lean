-- Prove2me | Theorems.hex_58.hex_72.Thm_GaussianSobolevReal_continuous_funUnique_symm
-- name    : GaussianSobolevReal.continuous_funUnique_symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:19:35.55218+00:00
-- url     : https://prove2.me/theorems/5872b638-eda0-52a8-a16d-98754c34089f
-- title:
--   Gaussian Sobolev Real: continuous fun Unique symm
-- statement:
--   The funUnique equivalence for Fin 1 is continuous.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L520-L522
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L520-L522

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure

theorem GaussianSobolevReal.continuous_funUnique_symm : Continuous (Equiv.funUnique (Fin 1) ℝ).symm := by sorry
