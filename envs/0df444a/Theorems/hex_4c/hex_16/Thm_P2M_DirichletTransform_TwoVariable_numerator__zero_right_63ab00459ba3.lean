-- Prove2me | Theorems.hex_4c.hex_16.Thm_P2M_DirichletTransform_TwoVariable_numerator__zero_right_63ab00459ba3
-- name    : P2M_DirichletTransform_TwoVariable_numerator__zero_right_63ab00459ba3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:58:17.406107+00:00
-- url     : https://prove2.me/theorems/4c1643ec-61cd-5870-8681-192c0203fc8a
-- title:
--   P2 M Dirichlet Transform Two Variable numerator  zero right 63ab00459ba3: P2 M Dirichlet Transform Two Variable numerator  zero right 63ab00459ba3
-- statement:
--   The P2 M Dirichlet Transform Two Variable numerator  zero right 63ab00459ba3 construction uses the P2 M Dirichlet Transform Two Variable numerator  zero right 63ab00459ba3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/Quadratic/Polynomial.lean#L18-L24
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/Quadratic/Polynomial.lean#L18-L24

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

theorem P2M_DirichletTransform_TwoVariable_numerator__zero_right_63ab00459ba3 (n : ℕ) (p q x : ℂ) :
    carlsonRPolynomialNumerator₂ n p q x 0 = (ascPochhammer ℂ n).eval p * x ^ n := by sorry

alias «DirichletTransform».«TwoVariable».«numerator₂_zero_right» := P2M_DirichletTransform_TwoVariable_numerator__zero_right_63ab00459ba3
