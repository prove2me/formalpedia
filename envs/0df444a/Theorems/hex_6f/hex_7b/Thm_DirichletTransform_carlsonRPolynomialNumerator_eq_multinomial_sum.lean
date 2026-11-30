-- Prove2me | Theorems.hex_6f.hex_7b.Thm_DirichletTransform_carlsonRPolynomialNumerator_eq_multinomial_sum
-- name    : DirichletTransform.carlsonRPolynomialNumerator_eq_multinomial_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:50:24.825595+00:00
-- url     : https://prove2.me/theorems/6f7b6949-01b3-45b0-b897-e2bc20ef50b5
-- title:
--   Dirichlet Transform: carlson RPolynomial Numerator eq multinomial sum
-- statement:
--   The Pochhammer numerator is the complete degree-`n` multinomial expansion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Coefficients.lean#L208-L262
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Coefficients.lean#L208-L262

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

theorem DirichletTransform.carlsonRPolynomialNumerator_eq_multinomial_sum (n : ℕ) (b z : ι → ℂ) :
    carlsonRPolynomialNumerator n b z =
      ∑ m ∈ piAntidiag (univ : Finset ι) n,
        (Nat.multinomial univ m : ℂ) * (∏ i, z i ^ m i) *
          ∏ i, (ascPochhammer ℂ (m i)).eval (b i) := by sorry
