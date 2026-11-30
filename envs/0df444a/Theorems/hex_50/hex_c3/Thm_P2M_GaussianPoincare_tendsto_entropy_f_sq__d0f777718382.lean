-- Prove2me | Theorems.hex_50.hex_c3.Thm_P2M_GaussianPoincare_tendsto_entropy_f_sq__d0f777718382
-- name    : P2M_GaussianPoincare_tendsto_entropy_f_sq__d0f777718382
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:24:18.137378+00:00
-- url     : https://prove2.me/theorems/50c30e14-dcfe-5e8a-bd7c-d71d729214f2
-- title:
--   P2 M Gaussian Poincare tendsto entropy f sq  d0f777718382: P2 M Gaussian Poincare tendsto entropy f sq  d0f777718382
-- statement:
--   Alternative formulation using the Ent notation.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L1237-L1240
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L1237-L1240

import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_f6.hex_66.Def_SLT_GaussianPoincare_LevyContinuity
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function Topology Complex
open scoped ENNReal Topology BoundedContinuousFunction
open GaussianPoincare
open EfronSteinApp RademacherApprox TaylorBound

theorem P2M_GaussianPoincare_tendsto_entropy_f_sq__d0f777718382 {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    Tendsto (fun n => Ent[(f · ^2) ; (rademacherLaw (n + 1)).toMeasure])
      atTop (𝓝 (Ent[(f · ^2) ; stdGaussianMeasure])) := by sorry

alias «GaussianPoincare».«tendsto_entropy_f_sq'» := P2M_GaussianPoincare_tendsto_entropy_f_sq__d0f777718382
