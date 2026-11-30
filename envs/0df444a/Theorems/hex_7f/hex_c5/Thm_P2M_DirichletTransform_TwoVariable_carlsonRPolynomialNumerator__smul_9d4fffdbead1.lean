-- Prove2me | Theorems.hex_7f.hex_c5.Thm_P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__smul_9d4fffdbead1
-- name    : P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__smul_9d4fffdbead1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:37:35.755765+00:00
-- url     : https://prove2.me/theorems/7fc50663-9c98-4e9f-aa30-62a3bb9c859b
-- title:
--   P2 M Dirichlet Transform Two Variable carlson RPolynomial Numerator  smul 9d4fffdbead1: P2 M Dirichlet Transform Two Variable carlson RPolynomial Numerator  smul 9d4fffdbead1
-- statement:
--   Homogeneity of the two-variable Pochhammer numerator, including exceptional parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/PolynomialDifferential.lean#L16-L23
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/PolynomialDifferential.lean#L16-L23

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

theorem P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__smul_9d4fffdbead1 (n : ℕ) (p q c x y : ℂ) :
    carlsonRPolynomialNumerator₂ n p q (c * x) (c * y) =
      c ^ n * carlsonRPolynomialNumerator₂ n p q x y := by sorry

alias «DirichletTransform».«TwoVariable».«carlsonRPolynomialNumerator₂_smul» := P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__smul_9d4fffdbead1
