-- Prove2me | Theorems.hex_9b.hex_23.Thm_DirichletTransform_TwoVariable_equalRContinued_eq_integral
-- name    : DirichletTransform.TwoVariable.equalRContinued_eq_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:56:42.046301+00:00
-- url     : https://prove2.me/theorems/9b23c802-6b4e-52ea-b0e7-075fd703aeb9
-- title:
--   Two Variable: equal RContinued eq integral
-- statement:
--   Agreement with the original integral wherever that integral converges.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/EqualParameter.lean#L209-L213
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/EqualParameter.lean#L209-L213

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

theorem DirichletTransform.TwoVariable.equalRContinued_eq_integral (t β x y : ℂ) (hz : pair x y ∈ carlsonRVariableDomain)
    (hβ : 0 < β.re) : equalRContinued t x y hz β = rIntegral t β β x y := by sorry
