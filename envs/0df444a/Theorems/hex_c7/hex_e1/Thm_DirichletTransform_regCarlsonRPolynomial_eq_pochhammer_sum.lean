-- Prove2me | Theorems.hex_c7.hex_e1.Thm_DirichletTransform_regCarlsonRPolynomial_eq_pochhammer_sum
-- name    : DirichletTransform.regCarlsonRPolynomial_eq_pochhammer_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:29:36.230656+00:00
-- url     : https://prove2.me/theorems/c7e12b4f-4f20-5caf-96d9-81f81551176d
-- title:
--   Dirichlet Transform: reg Carlson RPolynomial eq pochhammer sum
-- statement:
--   Carlson's regularized polynomial written explicitly in Pochhammer--Gamma form.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Coefficients.lean#L60-L69
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Coefficients.lean#L60-L69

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

theorem DirichletTransform.regCarlsonRPolynomial_eq_pochhammer_sum (n : ℕ) (b z : ι → ℂ) :
    regCarlsonRPolynomial n b z =
      ∑ m ∈ (carlsonPowerPolynomial n z).support,
        ((m.multinomial : ℂ) * m.prod (fun i e ↦ z i ^ e)) *
          ((∏ i, (ascPochhammer ℂ (m i)).eval (b i)) *
            (Gamma (∑ i, (b i + m i : ℂ)))⁻¹) := by sorry
