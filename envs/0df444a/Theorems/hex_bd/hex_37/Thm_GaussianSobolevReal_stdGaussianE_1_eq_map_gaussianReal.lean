-- Prove2me | Theorems.hex_bd.hex_37.Thm_GaussianSobolevReal_stdGaussianE_1_eq_map_gaussianReal
-- name    : GaussianSobolevReal.stdGaussianE_1_eq_map_gaussianReal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:18:38.145235+00:00
-- url     : https://prove2.me/theorems/bd375eed-49ab-56d5-90e1-c5d215b54870
-- title:
--   Gaussian Sobolev Real: std Gaussian E 1 eq map gaussian Real
-- statement:
--   The standard Gaussian on E 1 equals the 1D Gaussian transported via the equivalence.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L579-L587
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L579-L587

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure

theorem GaussianSobolevReal.stdGaussianE_1_eq_map_gaussianReal :
    stdGaussianE 1 =
      Measure.map equivE1Real.symm (gaussianReal 0 1) := by sorry
