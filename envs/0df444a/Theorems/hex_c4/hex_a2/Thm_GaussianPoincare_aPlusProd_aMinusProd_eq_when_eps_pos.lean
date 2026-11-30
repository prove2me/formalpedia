-- Prove2me | Theorems.hex_c4.hex_a2.Thm_GaussianPoincare_aPlusProd_aMinusProd_eq_when_eps_pos
-- name    : GaussianPoincare.aPlusProd_aMinusProd_eq_when_eps_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:16:45.903625+00:00
-- url     : https://prove2.me/theorems/c4a2cceb-0464-5ac9-ac5d-59d7b2e87722
-- title:
--   Gaussian Poincare: a Plus Prod a Minus Prod eq when eps pos
-- statement:
--   Key identity: When εᵢ = 1, we have aPlusProd = Sₙ and aMinusProd = Sₙ - 2/√n = shifted.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L958-L964
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L958-L964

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

theorem GaussianPoincare.aPlusProd_aMinusProd_eq_when_eps_pos (n : ℕ) [NeZero n] (x : RademacherSpace n)
    (hx : x 0 = 1) :
    aPlusProd n 0 x = rademacherSumProd n x ∧
    aMinusProd n 0 x = rademacherSumShifted n 0 x := by sorry
