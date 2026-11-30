-- Prove2me | Theorems.hex_95.hex_ff.Thm_DirichletTransform_regCarlsonRPolynomial_zero_variables
-- name    : DirichletTransform.regCarlsonRPolynomial_zero_variables
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:49:09.745056+00:00
-- url     : https://prove2.me/theorems/95ff29aa-4731-4937-8376-cf1e437991d8
-- title:
--   Dirichlet Transform: reg Carlson RPolynomial zero variables
-- statement:
--   If all Carlson variables vanish, every positive-degree Carlson polynomial vanishes.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Coefficients.lean#L182-L188
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Coefficients.lean#L182-L188

module
public import Definitions.hex_30.hex_13.Def_Carlson_RPolynomial_Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Nat.Choose.Multinomial
public import Definitions.hex_01.hex_04.Def_Carlson_RPolynomial_Coefficients
set_option autoImplicit true
@[expose] public section
open Complex Finset
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonRPolynomial_zero_variables (b : ι → ℂ) {n : ℕ} (hn : n ≠ 0) :
    regCarlsonRPolynomial n b (fun _ ↦ 0) = 0 := by sorry
