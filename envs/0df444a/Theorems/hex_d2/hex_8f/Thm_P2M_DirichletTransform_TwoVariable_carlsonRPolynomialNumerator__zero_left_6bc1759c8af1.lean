-- Prove2me | Theorems.hex_d2.hex_8f.Thm_P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__zero_left_6bc1759c8af1
-- name    : P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__zero_left_6bc1759c8af1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:18:55.672726+00:00
-- url     : https://prove2.me/theorems/d28f8731-dcad-5b53-9395-bd95b838343d
-- title:
--   P2 M Dirichlet Transform Two Variable carlson RPolynomial Numerator  zero left 6bc1759c8af1: P2 M Dirichlet Transform Two Variable carlson RPolynomial Numerator  zero left 6bc1759c8af1
-- statement:
--   Only one monomial survives when the first polynomial node vanishes.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/ParameterSymmetry.lean#L26-L38
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/ParameterSymmetry.lean#L26-L38

module
public import Definitions.hex_91.hex_03.Def_Carlson_TwoVariable_RPolynomial
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_e6.hex_00.Def_Carlson_TwoVariable_ParameterSymmetry
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__zero_left_6bc1759c8af1 (n : ℕ) (u v y : ℂ) :
    carlsonRPolynomialNumerator₂ n u v 0 y = (ascPochhammer ℂ n).eval v * y ^ n := by sorry

alias «DirichletTransform».«TwoVariable».«carlsonRPolynomialNumerator₂_zero_left» := P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__zero_left_6bc1759c8af1
