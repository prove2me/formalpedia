-- Prove2me | Theorems.hex_64.hex_d8.Thm_DirichletTransform_TwoVariable_regCarlsonRContinued_pair_eq
-- name    : DirichletTransform.TwoVariable.regCarlsonRContinued_pair_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:29:00.416129+00:00
-- url     : https://prove2.me/theorems/64d8c170-3781-41f7-9269-5df8ed6cd4e7
-- title:
--   Two Variable: reg Carlson RContinued pair eq
-- statement:
--   Compatibility with the general regularized R-function. The factor can vanish;
--   the equal-parameter regularization retains the removable values in that case.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/EqualParameter.lean#L175-L183
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/EqualParameter.lean#L175-L183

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

theorem DirichletTransform.TwoVariable.regCarlsonRContinued_pair_eq (t β x y : ℂ) (hz : pair x y ∈ carlsonRVariableDomain) :
    regCarlsonRContinued t (pair x y) hz (pair β β) =
      quadraticGammaRatio β * regEqualRContinued t x y hz β := by sorry
