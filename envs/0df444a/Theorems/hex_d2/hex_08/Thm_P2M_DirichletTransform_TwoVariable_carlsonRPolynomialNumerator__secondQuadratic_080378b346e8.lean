-- Prove2me | Theorems.hex_d2.hex_08.Thm_P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__secondQuadratic_080378b346e8
-- name    : P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__secondQuadratic_080378b346e8
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:30.920315+00:00
-- url     : https://prove2.me/theorems/d208f100-6212-5a86-9bb5-3e2097ea017f
-- title:
--   P2 M Dirichlet Transform Two Variable carlson RPolynomial Numerator  second Quadratic 080378b346e8: P2 M Dirichlet Transform Two Variable carlson RPolynomial Numerator  second Quadratic 080378b346e8
-- statement:
--   Division-free polynomial form of Carlson's involutive transformation 6.10-3.
--   Both transformed nodes must be squared: both sides are homogeneous of degree `2 * n`
--   in `x,y`.  Omitting the squares gives the false identity refuted above.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/Quadratic/Polynomial.lean#L215-L260
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/Quadratic/Polynomial.lean#L215-L260

module
public import Definitions.hex_d0.hex_0e.Def_Carlson_TwoVariable_Quadratic_Geometry
public import Definitions.hex_54.hex_f5.Def_Carlson_TwoVariable_PolynomialDifferential
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
public import Definitions.hex_4b.hex_b4.Def_Carlson_TwoVariable_Quadratic_Polynomial
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__secondQuadratic_080378b346e8
    (n : ℕ) (β x y : ℂ) :
    (ascPochhammer ℂ n).eval (1 - 2 * β - 2 * n) *
        carlsonRPolynomialNumerator₂ n β β (x ^ 2) (y ^ 2) =
      (ascPochhammer ℂ n).eval β *
        carlsonRPolynomialNumerator₂ n (1 / 2 - β - n) (1 / 2 - β - n)
          ((x + y) ^ 2) ((x - y) ^ 2) := by sorry

alias «DirichletTransform».«TwoVariable».«carlsonRPolynomialNumerator₂_secondQuadratic» := P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__secondQuadratic_080378b346e8
