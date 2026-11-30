-- Prove2me | Theorems.hex_7c.hex_b9.Thm_DirichletTransform_TwoVariable_sub_mul_regRContinued_neg_one_one_one
-- name    : DirichletTransform.TwoVariable.sub_mul_regRContinued_neg_one_one_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:58:17.742323+00:00
-- url     : https://prove2.me/theorems/7cb9bb06-a3f6-4d9e-88ea-bbe17f50179c
-- title:
--   Two Variable: sub mul reg RContinued neg one one one
-- statement:
--   The logarithmic base case in Carlson 8.5(2), without division by a node
--   difference. Thus the identity also holds on the diagonal.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/R.lean#L47-L99
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/R.lean#L47-L99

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

theorem DirichletTransform.TwoVariable.sub_mul_regRContinued_neg_one_one_one (x y : ℂ)
    (hz : pair x y ∈ carlsonRVariableDomain) :
    (y - x) * regCarlsonRContinued (-1) (pair x y) hz (pair 1 1) = log y - log x := by sorry
