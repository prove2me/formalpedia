-- Prove2me | Theorems.hex_cd.hex_09.Thm_GaussianSobolevReal_hasCompactSupport_fromE1Fun
-- name    : GaussianSobolevReal.hasCompactSupport_fromE1Fun
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:20:01.862724+00:00
-- url     : https://prove2.me/theorems/cd09751a-2eca-5cf1-b234-2535e20e53b6
-- title:
--   Gaussian Sobolev Real: has Compact Support from E1 Fun
-- statement:
--   If g : E 1 → ℝ has compact support, then fromE1Fun g has compact support on ℝ.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L720-L742
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L720-L742

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure

theorem GaussianSobolevReal.hasCompactSupport_fromE1Fun (g : GaussianSobolev.E 1 → ℝ) (hg : HasCompactSupport g) :
    HasCompactSupport (fromE1Fun g) := by sorry
