-- Prove2me | Theorems.hex_94.hex_e2.Thm_GaussianSobolevReal_measurable_funUnique_symm
-- name    : GaussianSobolevReal.measurable_funUnique_symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:18:39.490893+00:00
-- url     : https://prove2.me/theorems/94e27392-acf9-5ded-a75c-8d753ddb5974
-- title:
--   Gaussian Sobolev Real: measurable fun Unique symm
-- statement:
--   The funUnique equivalence for Fin 1 is measurable.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L525-L526
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L525-L526

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure

theorem GaussianSobolevReal.measurable_funUnique_symm : Measurable (Equiv.funUnique (Fin 1) ℝ).symm := by sorry
