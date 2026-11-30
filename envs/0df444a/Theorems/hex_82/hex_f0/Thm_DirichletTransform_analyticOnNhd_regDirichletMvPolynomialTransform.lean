-- Prove2me | Theorems.hex_82.hex_f0.Thm_DirichletTransform_analyticOnNhd_regDirichletMvPolynomialTransform
-- name    : DirichletTransform.analyticOnNhd_regDirichletMvPolynomialTransform
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:28:34.526756+00:00
-- url     : https://prove2.me/theorems/82f0c8cc-c884-5a5e-af37-9f66bfe32f5f
-- title:
--   Dirichlet Transform: analytic On Nhd reg Dirichlet Mv Polynomial Transform
-- statement:
--   The regularized Dirichlet transform of a multivariate polynomial is analytic in all
--   Dirichlet parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Polynomial.lean#L221-L228
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Polynomial.lean#L221-L228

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

theorem DirichletTransform.analyticOnNhd_regDirichletMvPolynomialTransform (p : MvPolynomial ι ℂ) :
    AnalyticOnNhd ℂ (regDirichletMvPolynomialTransform p) Set.univ := by sorry
