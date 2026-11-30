-- Prove2me | Theorems.hex_89.hex_36.Thm_DirichletTransform_differentiable_regDirichletMvPolynomialTransform
-- name    : DirichletTransform.differentiable_regDirichletMvPolynomialTransform
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:28:26.358461+00:00
-- url     : https://prove2.me/theorems/8936a2ba-5575-5974-a0bf-c6776d8c5cce
-- title:
--   Dirichlet Transform: differentiable reg Dirichlet Mv Polynomial Transform
-- statement:
--   The regularized Dirichlet polynomial transform is entire in all Dirichlet parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Polynomial.lean#L205-L216
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Polynomial.lean#L205-L216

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
set_option backward.isDefEq.respectTransparency false

theorem DirichletTransform.differentiable_regDirichletMvPolynomialTransform (p : MvPolynomial ι ℂ) :
    Differentiable ℂ (regDirichletMvPolynomialTransform p) := by sorry
