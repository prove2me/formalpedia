-- Prove2me | Theorems.hex_a7.hex_52.Thm_P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__transform_f4676eb4ae3a
-- name    : P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__transform_f4676eb4ae3a
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:36:31.308253+00:00
-- url     : https://prove2.me/theorems/a7523f98-c292-5203-80c3-81caa3486562
-- title:
--   P2 M Dirichlet Transform Two Variable carlson RPolynomial Numerator  transform f4676eb4ae3a: P2 M Dirichlet Transform Two Variable carlson RPolynomial Numerator  transform f4676eb4ae3a
-- statement:
--   Two-variable specialization of the division-free linear transformation.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/PolynomialDifferential.lean#L26-L38
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/PolynomialDifferential.lean#L26-L38

module
public import Definitions.hex_91.hex_03.Def_Carlson_TwoVariable_RPolynomial
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
public import Definitions.hex_54.hex_f5.Def_Carlson_TwoVariable_PolynomialDifferential
set_option autoImplicit true
@[expose] public section
open Complex Polynomial Finset
open scoped Classical
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__transform_f4676eb4ae3a (n : ℕ) (p q x y : ℂ) :
    carlsonRPolynomialNumerator₂ n p q x y =
      (-1 : ℂ) ^ n * carlsonRPolynomialNumerator₂ n (1 - p - q - n) q x (x - y) := by sorry

alias «DirichletTransform».«TwoVariable».«carlsonRPolynomialNumerator₂_transform» := P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__transform_f4676eb4ae3a
