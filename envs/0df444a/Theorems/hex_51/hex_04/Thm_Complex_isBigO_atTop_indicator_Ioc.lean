-- Prove2me | Theorems.hex_51.hex_04.Thm_Complex_isBigO_atTop_indicator_Ioc
-- name    : Complex.isBigO_atTop_indicator_Ioc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:06:27.439866+00:00
-- url     : https://prove2.me/theorems/51040446-7fe2-41d5-b475-894a786e8547
-- title:
--   Complex: is Big O at Top indicator Ioc
-- statement:
--   Compact support on `[0, a]` gives arbitrary polynomial decay at infinity.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/IncompleteMellin.lean#L328-L333
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/IncompleteMellin.lean#L328-L333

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

theorem Complex.isBigO_atTop_indicator_Ioc {a : ℝ} (K : ℝ → ℂ) (b : ℝ) :
    (Set.indicator (Ioc (0 : ℝ) a) K) =O[atTop] fun t : ℝ => t ^ (-b) := by sorry
