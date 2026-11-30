-- Prove2me | Theorems.hex_78.hex_4f.Thm_chernoff_bound_cgf
-- name    : chernoff_bound_cgf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:49:26.324806+00:00
-- url     : https://prove2.me/theorems/784f4321-bdf1-59b2-bfa4-8f1c4240914b
-- title:
--   chernoff bound cgf: chernoff bound cgf
-- statement:
--   Chernoff bound via cgf: For any t ≥ 0, P(X ≥ ε) ≤ exp(cgf(t) - t·ε).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MeasureInfrastructure.lean#L35-L39
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MeasureInfrastructure.lean#L35-L39

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
set_option autoImplicit false
open MeasureTheory Set Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]

theorem chernoff_bound_cgf {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} {ε t : ℝ} (ht : 0 ≤ t)
    (h_int : Integrable (fun ω => exp (t * X ω)) μ) :
    (μ {ω | ε ≤ X ω}).toReal ≤ exp (-t * ε + ProbabilityTheory.cgf X μ t) := by sorry
