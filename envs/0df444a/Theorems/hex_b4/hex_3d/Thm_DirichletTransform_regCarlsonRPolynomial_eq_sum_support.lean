-- Prove2me | Theorems.hex_b4.hex_3d.Thm_DirichletTransform_regCarlsonRPolynomial_eq_sum_support
-- name    : DirichletTransform.regCarlsonRPolynomial_eq_sum_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:29:17.212081+00:00
-- url     : https://prove2.me/theorems/b43dc022-8be2-5c29-983a-46c390506f22
-- title:
--   Dirichlet Transform: reg Carlson RPolynomial eq sum support
-- statement:
--   Carlson's regularized polynomial written as the finite sum of its total-degree `n`
--   multi-index terms.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Coefficients.lean#L44-L57
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Coefficients.lean#L44-L57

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

theorem DirichletTransform.regCarlsonRPolynomial_eq_sum_support (n : ℕ) (b z : ι → ℂ) :
    regCarlsonRPolynomial n b z =
      ∑ m ∈ (carlsonPowerPolynomial n z).support,
        ((m.multinomial : ℂ) * m.prod (fun i e ↦ z i ^ e)) *
          regDirichletMonomialTransform (m : ι → ℕ) b := by sorry
