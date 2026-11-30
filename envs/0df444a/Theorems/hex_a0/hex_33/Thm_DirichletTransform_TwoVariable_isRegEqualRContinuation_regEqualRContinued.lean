-- Prove2me | Theorems.hex_a0.hex_33.Thm_DirichletTransform_TwoVariable_isRegEqualRContinuation_regEqualRContinued
-- name    : DirichletTransform.TwoVariable.isRegEqualRContinuation_regEqualRContinued
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:02:24.391271+00:00
-- url     : https://prove2.me/theorems/a03321b4-8e27-58a8-8ba1-407c2d41c815
-- title:
--   Two Variable: is Reg Equal RContinuation reg Equal RContinued
-- statement:
--   The chosen continuation satisfies the native characterization.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/EqualParameter.lean#L145-L148
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/EqualParameter.lean#L145-L148

module
public import Definitions.hex_cf.hex_7a.Def_Carlson_TwoVariable_QuadraticContinuation
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Definitions.hex_53.hex_1c.Def_Carlson_TwoVariable_EqualParameter
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.isRegEqualRContinuation_regEqualRContinued (t x y : ℂ)
    (hz : pair x y ∈ carlsonRVariableDomain) :
    IsRegEqualRContinuation t x y (regEqualRContinued t x y hz) := by sorry
