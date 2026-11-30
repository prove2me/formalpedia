-- Prove2me | Theorems.hex_55.hex_87.Thm_Complex_analyticOn_regIncompleteMellin
-- name    : Complex.analyticOn_regIncompleteMellin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:06:31.256264+00:00
-- url     : https://prove2.me/theorems/55875988-133d-4abd-9246-3179feb25a24
-- title:
--   Complex: analytic On reg Incomplete Mellin
-- statement:
--   The regularized incomplete Mellin transform of a continuous integrand is holomorphic
--   on `{0 < re α}`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/IncompleteMellin.lean#L353-L376
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/IncompleteMellin.lean#L353-L376

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Definitions.hex_43.hex_cd.Def_Pochhammer_IncompleteMellin
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory Set Filter intervalIntegral
open scoped Topology
public section
noncomputable section
open Complex

theorem Complex.analyticOn_regIncompleteMellin {a : ℝ} (_ha : 0 < a) {K : ℝ → ℂ}
    (hK : ContinuousOn K (Icc 0 a)) :
    AnalyticOn ℂ (fun α => regIncompleteMellin α a K) {α : ℂ | 0 < α.re} := by sorry
