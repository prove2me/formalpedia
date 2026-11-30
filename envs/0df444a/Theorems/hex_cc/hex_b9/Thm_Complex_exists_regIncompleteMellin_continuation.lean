-- Prove2me | Theorems.hex_cc.hex_b9.Thm_Complex_exists_regIncompleteMellin_continuation
-- name    : Complex.exists_regIncompleteMellin_continuation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:14:40.050365+00:00
-- url     : https://prove2.me/theorems/ccb95138-35d8-579d-9f9a-7bb10c80241d
-- title:
--   Complex: exists reg Incomplete Mellin continuation
-- statement:
--   Finite differentiability of the integrand yields an analytic continuation of the
--   regularized incomplete Mellin transform from `{0 < re α}` to `{-(N : ℝ) < re α}`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/IncompleteMellin.lean#L551-L613
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/IncompleteMellin.lean#L551-L613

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

theorem Complex.exists_regIncompleteMellin_continuation {N : ℕ} {a : ℝ} (ha : 0 < a) (_ha1 : a ≤ 1)
    {K : ℝ → ℂ} (hK : ContDiffOn ℝ N K (Icc 0 a)) :
    ∃ Φ : ℂ → ℂ,
      AnalyticOn ℂ Φ {α : ℂ | -(N : ℝ) < α.re} ∧
        Set.EqOn Φ (fun α => regIncompleteMellin α a K) {α : ℂ | 0 < α.re} := by sorry
