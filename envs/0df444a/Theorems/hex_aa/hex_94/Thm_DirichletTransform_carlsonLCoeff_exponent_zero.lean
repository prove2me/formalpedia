-- Prove2me | Theorems.hex_aa.hex_94.Thm_DirichletTransform_carlsonLCoeff_exponent_zero
-- name    : DirichletTransform.carlsonLCoeff_exponent_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:10:44.983247+00:00
-- url     : https://prove2.me/theorems/aa942f2d-dfe3-5775-bcce-6bc47d8e7fcf
-- title:
--   Dirichlet Transform: carlson LCoeff exponent zero
-- statement:
--   At exponent zero the Taylor coefficients are those of `log (1 + x)`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Series.lean#L74-L82
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Series.lean#L74-L82

module
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_a0.hex_2e.Def_Carlson_RPolynomial_TaylorContinuation
public import Definitions.hex_10.hex_89.Def_Carlson_L_Series
set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonLCoeff_exponent_zero (n : ℕ) :
    carlsonLCoeff n 0 = -(-1 : ℂ) ^ n / n := by sorry
