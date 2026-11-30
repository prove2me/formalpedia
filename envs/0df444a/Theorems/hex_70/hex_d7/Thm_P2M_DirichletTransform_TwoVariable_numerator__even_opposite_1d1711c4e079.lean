-- Prove2me | Theorems.hex_70.hex_d7.Thm_P2M_DirichletTransform_TwoVariable_numerator__even_opposite_1d1711c4e079
-- name    : P2M_DirichletTransform_TwoVariable_numerator__even_opposite_1d1711c4e079
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:15:43.635513+00:00
-- url     : https://prove2.me/theorems/70d72f2a-52c7-5bf9-b6ec-98a8895fe2be
-- title:
--   P2 M Dirichlet Transform Two Variable numerator  even opposite 1d1711c4e079: P2 M Dirichlet Transform Two Variable numerator  even opposite 1d1711c4e079
-- statement:
--   The even moments on opposite nodes, in division-free form.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/Quadratic/Polynomial.lean#L145-L159
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/Quadratic/Polynomial.lean#L145-L159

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

theorem P2M_DirichletTransform_TwoVariable_numerator__even_opposite_1d1711c4e079 (n : ℕ) (β w : ℂ) :
    carlsonRPolynomialNumerator₂ (2 * n) β β w (-w) =
      4 ^ n * (ascPochhammer ℂ n).eval β *
        (ascPochhammer ℂ n).eval (1 / 2) * w ^ (2 * n) := by sorry

alias «DirichletTransform».«TwoVariable».«numerator₂_even_opposite» := P2M_DirichletTransform_TwoVariable_numerator__even_opposite_1d1711c4e079
