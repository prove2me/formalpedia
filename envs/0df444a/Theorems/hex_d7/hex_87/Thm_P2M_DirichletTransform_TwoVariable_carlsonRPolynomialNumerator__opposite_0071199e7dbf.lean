-- Prove2me | Theorems.hex_d7.hex_87.Thm_P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__opposite_0071199e7dbf
-- name    : P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__opposite_0071199e7dbf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:12:04.290692+00:00
-- url     : https://prove2.me/theorems/d787bd8d-0645-4d54-af41-d6b92fb42eae
-- title:
--   P2 M Dirichlet Transform Two Variable carlson RPolynomial Numerator  opposite 0071199e7dbf: P2 M Dirichlet Transform Two Variable carlson RPolynomial Numerator  opposite 0071199e7dbf
-- statement:
--   On a pair of opposite variables, homogeneity reduces the numerator to its value at
--   `(1, -1)`. This isolates the scalar coefficient evaluated in [Carl77, Theorem 6.9-1].
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/RPolynomial.lean#L124-L134
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/RPolynomial.lean#L124-L134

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

theorem P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__opposite_0071199e7dbf (n : ℕ) (b₀ b₁ x : ℂ) :
    carlsonRPolynomialNumerator₂ n b₀ b₁ x (-x) =
      x ^ n * carlsonRPolynomialNumerator₂ n b₀ b₁ 1 (-1) := by sorry

alias «DirichletTransform».«TwoVariable».«carlsonRPolynomialNumerator₂_opposite» := P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__opposite_0071199e7dbf
