-- Prove2me | Theorems.hex_75.hex_0f.Thm_DirichletTransform_TwoVariable_secondQuadratic_unsquared_counterexample
-- name    : DirichletTransform.TwoVariable.secondQuadratic_unsquared_counterexample
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:17:41.593453+00:00
-- url     : https://prove2.me/theorems/750fdb79-bd8a-5bb6-aa61-13fb5e9e7773
-- title:
--   Two Variable: second Quadratic unsquared counterexample
-- statement:
--   Regression check: the version of the second quadratic identity with unsquared
--   right-hand nodes is false, already for `n = β = 1`, `x = 2`, `y = 0`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/Quadratic/Polynomial.lean#L204-L210
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/Quadratic/Polynomial.lean#L204-L210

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

theorem DirichletTransform.TwoVariable.secondQuadratic_unsquared_counterexample :
    (ascPochhammer ℂ 1).eval (1 - 2 * 1 - 2 * 1) *
        carlsonRPolynomialNumerator₂ 1 1 1 (2 ^ 2) (0 ^ 2) ≠
      (ascPochhammer ℂ 1).eval 1 *
        carlsonRPolynomialNumerator₂ 1 (1 / 2 - 1 - 1) (1 / 2 - 1 - 1)
          (2 + 0) (2 - 0) := by sorry
