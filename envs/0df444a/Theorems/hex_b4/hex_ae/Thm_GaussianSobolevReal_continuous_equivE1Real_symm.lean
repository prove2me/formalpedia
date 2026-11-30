-- Prove2me | Theorems.hex_b4.hex_ae.Thm_GaussianSobolevReal_continuous_equivE1Real_symm
-- name    : GaussianSobolevReal.continuous_equivE1Real_symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:19:43.713659+00:00
-- url     : https://prove2.me/theorems/b4ae489c-b024-5f5f-9039-fbbe5aeff535
-- title:
--   Gaussian Sobolev Real: continuous equiv E1 Real symm
-- statement:
--   The equivE1Real.symm is continuous.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L553-L554
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L553-L554

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure

theorem GaussianSobolevReal.continuous_equivE1Real_symm : Continuous equivE1Real.symm := by sorry
