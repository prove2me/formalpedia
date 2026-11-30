-- Prove2me | Theorems.hex_aa.hex_0e.Thm_DirichletTransform_carlsonPartialDeriv_carlsonRPolynomialNumerator_succ
-- name    : DirichletTransform.carlsonPartialDeriv_carlsonRPolynomialNumerator_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:50:25.491775+00:00
-- url     : https://prove2.me/theorems/aa0edcab-b460-4fee-95a4-496e673a33ad
-- title:
--   Dirichlet Transform: carlson Partial Deriv carlson RPolynomial Numerator succ
-- statement:
--   Differentiating a node lowers the degree and raises the corresponding parameter.
--   The numerator formulation has no exceptional-parameter exclusions.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Differential.lean#L66-L130
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Differential.lean#L66-L130

module
public import Definitions.hex_01.hex_04.Def_Carlson_RPolynomial_Coefficients
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Definitions.hex_c1.hex_ae.Def_Carlson_RPolynomial_Differential
set_option autoImplicit true
@[expose] public section
open Complex Finset ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonPartialDeriv_carlsonRPolynomialNumerator_succ
    (n : ℕ) (i : ι) (b z : ι → ℂ) :
    carlsonPartialDeriv i (carlsonRPolynomialNumerator (n + 1) b) z =
      (n + 1 : ℂ) * b i * carlsonRPolynomialNumerator n (addDirichletUnit b i) z := by sorry
