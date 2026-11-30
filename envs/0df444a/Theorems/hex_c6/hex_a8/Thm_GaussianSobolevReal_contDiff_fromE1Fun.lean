-- Prove2me | Theorems.hex_c6.hex_a8.Thm_GaussianSobolevReal_contDiff_fromE1Fun
-- name    : GaussianSobolevReal.contDiff_fromE1Fun
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:20:01.036297+00:00
-- url     : https://prove2.me/theorems/c6a80b6a-e889-5043-a9d7-a1d1b645cc43
-- title:
--   Gaussian Sobolev Real: cont Diff from E1 Fun
-- statement:
--   If g : E 1 → ℝ is smooth, then fromE1Fun g is smooth on ℝ.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L714-L717
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L714-L717

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure

theorem GaussianSobolevReal.contDiff_fromE1Fun (g : GaussianSobolev.E 1 → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (fromE1Fun g) := by sorry
