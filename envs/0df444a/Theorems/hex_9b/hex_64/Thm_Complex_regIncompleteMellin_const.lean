-- Prove2me | Theorems.hex_9b.hex_64.Thm_Complex_regIncompleteMellin_const
-- name    : Complex.regIncompleteMellin_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:13:47.502666+00:00
-- url     : https://prove2.me/theorems/9b64113e-4c5e-45ca-bbbf-711849d026f1
-- title:
--   Complex: reg Incomplete Mellin const
-- statement:
--   Evaluating the Mellin transform of a constant.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/IncompleteMellin.lean#L146-L157
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/IncompleteMellin.lean#L146-L157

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

theorem Complex.regIncompleteMellin_const {α : ℂ} {a : ℝ} (hα : 0 < α.re) (ha : 0 < a) (c : ℂ) :
    regIncompleteMellin α a (fun _ => c) =
      c * (a : ℂ) ^ α * (Gamma (α + 1))⁻¹ := by sorry
