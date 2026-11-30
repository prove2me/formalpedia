-- Prove2me | Theorems.hex_da.hex_43.Thm_ProbabilityTheory_regDirichletIntegral_analyticOn
-- name    : ProbabilityTheory.regDirichletIntegral_analyticOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:47:56.504679+00:00
-- url     : https://prove2.me/theorems/da43f6fe-d3db-4d85-8f60-4210ff1ec6c1
-- title:
--   Probability Theory: reg Dirichlet Integral analytic On
-- statement:
--   If `f` is continuous on the closed standard simplex, then
--   `b ↦ regDirichletIntegral b f` is analytic on the domain of absolute convergence.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Complex/Analytic.lean#L86-L219
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Complex/Analytic.lean#L86-L219

module
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Definitions.hex_08.hex_26.Def_Dirichlet_Complex_Analytic
set_option autoImplicit true
@[expose] public section
open Complex Fintype Filter MeasureTheory MeasureTheory.Measure
open scoped Topology Classical
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]

theorem ProbabilityTheory.regDirichletIntegral_analyticOn {f : (ι → ℝ) → ℂ}
    (hf : ContinuousOn f (Convexity.StdSimplex.coordinateSet ℝ ι)) :
    AnalyticOn ℂ (fun b ↦ regDirichletIntegral b f) mvBetaConvergent := by sorry
