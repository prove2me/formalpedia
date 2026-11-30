-- Prove2me | Theorems.hex_98.hex_7a.Thm_DirichletTransform_TwoVariable_regRPolynomial_eq_zero_of_odd
-- name    : DirichletTransform.TwoVariable.regRPolynomial_eq_zero_of_odd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:12:21.641867+00:00
-- url     : https://prove2.me/theorems/987a3dc0-f43a-524f-b4fb-6b276554b625
-- title:
--   Two Variable: reg RPolynomial eq zero of odd
-- statement:
--   The regularized equal-parameter Carlson polynomial of odd degree vanishes at opposite
--   variables. This is the regularized form of [Carl77, Theorem 6.9-1].
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/RPolynomial.lean#L181-L184
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/RPolynomial.lean#L181-L184

module
public import Definitions.hex_f6.hex_b0.Def_Carlson_TwoVariable_RPolynomial_Basic
public import Definitions.hex_23.hex_d7.Def_Carlson_RPolynomial_Transform
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Definitions.hex_91.hex_03.Def_Carlson_TwoVariable_RPolynomial
set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.regRPolynomial_eq_zero_of_odd (n : ℕ) (hn : Odd n) (b x : ℂ) :
    regRPolynomial n b b x (-x) = 0 := by sorry
