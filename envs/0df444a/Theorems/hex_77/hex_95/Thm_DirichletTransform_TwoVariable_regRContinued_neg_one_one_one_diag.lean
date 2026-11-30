-- Prove2me | Theorems.hex_77.hex_95.Thm_DirichletTransform_TwoVariable_regRContinued_neg_one_one_one_diag
-- name    : DirichletTransform.TwoVariable.regRContinued_neg_one_one_one_diag
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:31.376363+00:00
-- url     : https://prove2.me/theorems/7795cb29-c753-4c47-8701-9f61090c2f18
-- title:
--   Two Variable: reg RContinued neg one one one diag
-- statement:
--   The diagonal value completing the logarithmic base case.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/R.lean#L110-L120
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/R.lean#L110-L120

module
public import Definitions.hex_9a.hex_5b.Def_Carlson_TwoVariable_R_Basic
public import Definitions.hex_f6.hex_b0.Def_Carlson_TwoVariable_RPolynomial_Basic
public import Definitions.hex_d6.hex_e9.Def_Carlson_R_SingleIntegral_Continuation
public import Definitions.hex_cf.hex_83.Def_Carlson_TwoVariable_R
set_option autoImplicit true
@[expose] public section
open Complex Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.regRContinued_neg_one_one_one_diag (x : ℂ)
    (hz : pair x x ∈ carlsonRVariableDomain) :
    regCarlsonRContinued (-1) (pair x x) hz (pair 1 1) = x⁻¹ := by sorry
