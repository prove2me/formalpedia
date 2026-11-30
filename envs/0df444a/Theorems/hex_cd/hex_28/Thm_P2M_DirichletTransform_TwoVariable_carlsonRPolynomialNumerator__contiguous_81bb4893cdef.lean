-- Prove2me | Theorems.hex_cd.hex_28.Thm_P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__contiguous_81bb4893cdef
-- name    : P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__contiguous_81bb4893cdef
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:57:24.467421+00:00
-- url     : https://prove2.me/theorems/cd28b67f-71a5-5ed8-b6d1-120a515803d7
-- title:
--   P2 M Dirichlet Transform Two Variable carlson RPolynomial Numerator  contiguous 81bb4893cdef: P2 M Dirichlet Transform Two Variable carlson RPolynomial Numerator  contiguous 81bb4893cdef
-- statement:
--   A division-free contiguous relation transferring one unit between the parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/PolynomialDifferential.lean#L109-L142
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/PolynomialDifferential.lean#L109-L142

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

theorem P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__contiguous_81bb4893cdef (n : ℕ) (p q x y : ℂ) :
    (q - 1) * carlsonRPolynomialNumerator₂ (n + 1) p q x y +
      (n + 1 : ℂ) * (p + q + n) * x *
        carlsonRPolynomialNumerator₂ n (p + 1) (q - 1) x y =
      (q + n) * carlsonRPolynomialNumerator₂ (n + 1) (p + 1) (q - 1) x y := by sorry

alias «DirichletTransform».«TwoVariable».«carlsonRPolynomialNumerator₂_contiguous» := P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__contiguous_81bb4893cdef
