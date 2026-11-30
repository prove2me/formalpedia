-- Prove2me | Theorems.hex_9f.hex_8d.Thm_DirichletTransform_TwoVariable_regRPolynomial_swap
-- name    : DirichletTransform.TwoVariable.regRPolynomial_swap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:00.721872+00:00
-- url     : https://prove2.me/theorems/9f8d3d46-883a-537d-9200-076c79992252
-- title:
--   Two Variable: reg RPolynomial swap
-- statement:
--   Simultaneously exchanging the two parameters and variables leaves the regularized
--   two-variable R-polynomial unchanged.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/RPolynomial.lean#L171-L177
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/RPolynomial.lean#L171-L177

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

theorem DirichletTransform.TwoVariable.regRPolynomial_swap (n : ℕ) (b₀ b₁ x y : ℂ) :
    regRPolynomial n b₁ b₀ y x = regRPolynomial n b₀ b₁ x y := by sorry
