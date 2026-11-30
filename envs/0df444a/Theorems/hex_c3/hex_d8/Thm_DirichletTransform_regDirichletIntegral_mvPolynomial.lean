-- Prove2me | Theorems.hex_c3.hex_d8.Thm_DirichletTransform_regDirichletIntegral_mvPolynomial
-- name    : DirichletTransform.regDirichletIntegral_mvPolynomial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:25:41.498057+00:00
-- url     : https://prove2.me/theorems/c3d80d33-bd29-5b7d-a2bc-162608f65a83
-- title:
--   Dirichlet Transform: reg Dirichlet Integral mv Polynomial
-- statement:
--   On its domain of definition the `regDirichletIntegral` of a multivariate polynomial equals
--   its regularized Dirichlet polynomial transform.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Polynomial.lean#L147-L168
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Polynomial.lean#L147-L168

module
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Analytic.Polynomial
public import Definitions.hex_c9.hex_d0.Def_Dirichlet_Polynomial
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory MeasureTheory.Measure Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regDirichletIntegral_mvPolynomial (b : ι → ℂ) (hb : b ∈ mvBetaConvergent)
    (p : MvPolynomial ι ℂ) :
    regDirichletIntegral b (fun u : ι → ℝ ↦ p.eval fun i ↦ (u i : ℂ)) =
      regDirichletMvPolynomialTransform p b := by sorry
