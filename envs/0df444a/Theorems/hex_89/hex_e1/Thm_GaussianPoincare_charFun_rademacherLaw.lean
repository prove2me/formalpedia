-- Prove2me | Theorems.hex_89.hex_e1.Thm_GaussianPoincare_charFun_rademacherLaw
-- name    : GaussianPoincare.charFun_rademacherLaw
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:15:22.86021+00:00
-- url     : https://prove2.me/theorems/89e13de8-cf1c-5218-b1e7-c4607054b2cd
-- title:
--   Gaussian Poincare: char Fun rademacher Law
-- statement:
--   The characteristic function of the sum of n IID Rademacher variables
--   scaled by (√n)⁻¹ is (cos(t/√n))ⁿ.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L127-L144
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L127-L144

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

theorem GaussianPoincare.charFun_rademacherLaw (n : ℕ) [NeZero n] (t : ℝ) :
    charFun (rademacherLaw n).toMeasure t = (Real.cos (t / Real.sqrt n)) ^ n := by sorry
