-- Prove2me | Theorems.hex_87.hex_5e.Thm_P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__swap_bf9f40a226dc
-- name    : P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__swap_bf9f40a226dc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:57:10.942091+00:00
-- url     : https://prove2.me/theorems/875e80fa-bffd-4811-9790-26590500b7ef
-- title:
--   P2 M Dirichlet Transform Two Variable carlson RPolynomial Numerator  swap bf9f40a226dc: P2 M Dirichlet Transform Two Variable carlson RPolynomial Numerator  swap bf9f40a226dc
-- statement:
--   Simultaneously exchanging the two parameters and variables leaves the two-variable
--   Pochhammer numerator unchanged.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/RPolynomial.lean#L96-L108
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/RPolynomial.lean#L96-L108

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

theorem P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__swap_bf9f40a226dc (n : ℕ) (b₀ b₁ x y : ℂ) :
    carlsonRPolynomialNumerator₂ n b₁ b₀ y x =
      carlsonRPolynomialNumerator₂ n b₀ b₁ x y := by sorry

alias «DirichletTransform».«TwoVariable».«carlsonRPolynomialNumerator₂_swap» := P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__swap_bf9f40a226dc
