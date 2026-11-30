-- Prove2me | Theorems.hex_4a.hex_0e.Thm_DirichletTransform_TwoVariable_carlsonPowerPolynomial_pair_smul
-- name    : DirichletTransform.TwoVariable.carlsonPowerPolynomial_pair_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:08.505846+00:00
-- url     : https://prove2.me/theorems/4a0e81ec-a819-5707-b992-caa7c1671f7f
-- title:
--   Two Variable: carlson Power Polynomial pair smul
-- statement:
--   The two-variable Carlson power kernel is homogeneous of degree `n`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/RPolynomial.lean#L187-L194
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/RPolynomial.lean#L187-L194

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

theorem DirichletTransform.TwoVariable.carlsonPowerPolynomial_pair_smul (n : ℕ) (a x y : ℂ) :
    carlsonPowerPolynomial n (pair (a * x) (a * y)) =
      MvPolynomial.C (a ^ n) * carlsonPowerPolynomial n (pair x y) := by sorry
