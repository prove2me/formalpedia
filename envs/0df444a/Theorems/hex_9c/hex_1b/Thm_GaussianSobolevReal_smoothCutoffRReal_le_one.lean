-- Prove2me | Theorems.hex_9c.hex_1b.Thm_GaussianSobolevReal_smoothCutoffRReal_le_one
-- name    : GaussianSobolevReal.smoothCutoffRReal_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:46:22.640032+00:00
-- url     : https://prove2.me/theorems/9c1b023f-e234-51c6-bcf4-f7856e76697e
-- title:
--   Gaussian Sobolev Real: smooth Cutoff RReal le one
-- statement:
--   The Gaussian Sobolev Real construction uses the smooth Cutoff RReal le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L405-L406
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L405-L406

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure

theorem GaussianSobolevReal.smoothCutoffRReal_le_one (R : ℝ) (x : ℝ) : smoothCutoffRReal R x ≤ 1 := by sorry
