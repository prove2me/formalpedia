-- Prove2me | Theorems.hex_89.hex_a5.Thm_GaussianSobolevReal_eLpNorm_toE1Fun_eq
-- name    : GaussianSobolevReal.eLpNorm_toE1Fun_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:48:31.499732+00:00
-- url     : https://prove2.me/theorems/89a5f285-6581-5834-af39-b5a6a16168d7
-- title:
--   Gaussian Sobolev Real: e Lp Norm to E1 Fun eq
-- statement:
--   The eLpNorm of f on ℝ with gaussianReal 0 1 equals the eLpNorm of toE1Fun f
--       on E 1 with stdGaussianE 1.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L593-L612
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L593-L612

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure

theorem GaussianSobolevReal.eLpNorm_toE1Fun_eq (f : ℝ → ℝ) (p : ℝ≥0∞)
    (hf : AEStronglyMeasurable f (gaussianReal 0 1)) :
    eLpNorm (toE1Fun f) p (stdGaussianE 1) = eLpNorm f p (gaussianReal 0 1) := by sorry
