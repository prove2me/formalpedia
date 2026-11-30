-- Prove2me | Theorems.hex_ad.hex_6a.Thm_GaussianSobolevReal_gaussianSobolevNormSq_fromE1Fun
-- name    : GaussianSobolevReal.gaussianSobolevNormSq_fromE1Fun
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:20:03.866126+00:00
-- url     : https://prove2.me/theorems/ad6a9117-6558-5e8e-a601-c7eb83930234
-- title:
--   Gaussian Sobolev Real: gaussian Sobolev Norm Sq from E1 Fun
-- statement:
--   The Gaussian Sobolev norm squared of fromE1Fun g on ℝ equals that of g on E 1.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L747-L786
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L747-L786

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure

theorem GaussianSobolevReal.gaussianSobolevNormSq_fromE1Fun (g : GaussianSobolev.E 1 → ℝ) (hg_smooth : ContDiff ℝ 1 g) :
    GaussianSobolevNormSqReal (fromE1Fun g) (gaussianReal 0 1) =
      GaussianSobolev.GaussianSobolevNormSq 1 g (stdGaussianE 1) := by sorry
