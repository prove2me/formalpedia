-- Prove2me | Theorems.hex_b4.hex_0e.Thm_P2M_DirichletTransform_TwoVariable_regRPolynomial_eq_numerator__mul_one_div_Gamma_4fdeca848135
-- name    : P2M_DirichletTransform_TwoVariable_regRPolynomial_eq_numerator__mul_one_div_Gamma_4fdeca848135
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:57:12.776876+00:00
-- url     : https://prove2.me/theorems/b40ec1f2-0efd-590a-a021-4973007b4806
-- title:
--   P2 M Dirichlet Transform Two Variable reg RPolynomial eq numerator  mul one div Gamma 4fdeca848135: P2 M Dirichlet Transform Two Variable reg RPolynomial eq numerator  mul one div Gamma 4fdeca848135
-- statement:
--   The two-variable regularized Carlson polynomial in terms of its explicit Pochhammer
--   numerator.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/RPolynomial.lean#L160-L167
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/RPolynomial.lean#L160-L167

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

theorem P2M_DirichletTransform_TwoVariable_regRPolynomial_eq_numerator__mul_one_div_Gamma_4fdeca848135
    (n : ℕ) (b₀ b₁ x y : ℂ) :
    regRPolynomial n b₀ b₁ x y =
      carlsonRPolynomialNumerator₂ n b₀ b₁ x y *
        (Gamma (b₀ + b₁ + n))⁻¹ := by sorry

alias «DirichletTransform».«TwoVariable».«regRPolynomial_eq_numerator₂_mul_one_div_Gamma» := P2M_DirichletTransform_TwoVariable_regRPolynomial_eq_numerator__mul_one_div_Gamma_4fdeca848135
