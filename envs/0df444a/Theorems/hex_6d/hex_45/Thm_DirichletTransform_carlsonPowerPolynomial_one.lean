-- Prove2me | Theorems.hex_6d.hex_45.Thm_DirichletTransform_carlsonPowerPolynomial_one
-- name    : DirichletTransform.carlsonPowerPolynomial_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:48:53.511288+00:00
-- url     : https://prove2.me/theorems/6d45a3e5-158d-431b-a67b-4c9f52f225f5
-- title:
--   Dirichlet Transform: carlson Power Polynomial one
-- statement:
--   Carlson's degree-one power polynomial is its defining affine polynomial.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Coefficients.lean#L170-L172
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Coefficients.lean#L170-L172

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

theorem DirichletTransform.carlsonPowerPolynomial_one (z : ι → ℂ) :
    carlsonPowerPolynomial 1 z = carlsonAffinePolynomial z := by sorry
