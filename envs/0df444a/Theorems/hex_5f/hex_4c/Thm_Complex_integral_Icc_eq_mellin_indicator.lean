-- Prove2me | Theorems.hex_5f.hex_4c.Thm_Complex_integral_Icc_eq_mellin_indicator
-- name    : Complex.integral_Icc_eq_mellin_indicator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:06:27.453083+00:00
-- url     : https://prove2.me/theorems/5f4c728f-74a4-45a6-8e61-59606a58be2e
-- title:
--   Complex: integral Icc eq mellin indicator
-- statement:
--   Extending a compactly supported integrand by zero, the incomplete Mellin integral agrees
--   with Mathlib's Mellin transform.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/IncompleteMellin.lean#L302-L315
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/IncompleteMellin.lean#L302-L315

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

theorem Complex.integral_Icc_eq_mellin_indicator {α : ℂ} {a : ℝ} {K : ℝ → ℂ} :
    (∫ t in Icc (0 : ℝ) a, (t : ℂ) ^ (α - 1) * K t) =
      mellin (Set.indicator (Ioc (0 : ℝ) a) K) α := by sorry
