-- Prove2me | Theorems.hex_c3.hex_5c.Thm_DirichletTransform_coeff_carlsonPowerPolynomial
-- name    : DirichletTransform.coeff_carlsonPowerPolynomial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:49:42.904878+00:00
-- url     : https://prove2.me/theorems/c35cfb6d-cecc-5ca0-b533-91929ca819a2
-- title:
--   Dirichlet Transform: coeff carlson Power Polynomial
-- statement:
--   The coefficient form of the multinomial theorem for Carlson's homogeneous power
--   polynomial.  This is the algebraic core of Carlson's representation 6.2-1.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Coefficients.lean#L24-L33
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Coefficients.lean#L24-L33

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

theorem DirichletTransform.coeff_carlsonPowerPolynomial (n : ℕ) (z : ι → ℂ) (m : ι →₀ ℕ) :
    (carlsonPowerPolynomial n z).coeff m =
      if m.sum (fun _ e ↦ e) = n then
        (m.multinomial : ℂ) * m.prod (fun i e ↦ z i ^ e)
      else 0 := by sorry
