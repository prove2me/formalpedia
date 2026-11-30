-- Prove2me | Theorems.hex_5f.hex_ed.Thm_DirichletTransform_analyticOnNhd_regCarlsonTaylorSeries_joint
-- name    : DirichletTransform.analyticOnNhd_regCarlsonTaylorSeries_joint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:04:22.533047+00:00
-- url     : https://prove2.me/theorems/5fed8dd9-57bf-580a-964c-18faaeb887fe
-- title:
--   Dirichlet Transform: analytic On Nhd reg Carlson Taylor Series joint
-- statement:
--   The joint holomorphy conclusion of Carlson's Theorem 6.3-1. There are no
--   Dirichlet-parameter exclusions, and the node domain is the full product of disks.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/TaylorContinuation.lean#L210-L225
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/TaylorContinuation.lean#L210-L225

module
public import Definitions.hex_29.hex_8e.Def_Carlson_RPolynomial_PowerSeries
public import Definitions.hex_e4.hex_a2.Def_Carlson_RPolynomial_SharpEstimates
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Mathlib.Analysis.Complex.TaylorSeries
public import Definitions.hex_a0.hex_2e.Def_Carlson_RPolynomial_TaylorContinuation
set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical Topology NNReal ENNReal
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.analyticOnNhd_regCarlsonTaylorSeries_joint {A : ℂ} {R : ℝ}
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.ball A R)) :
    AnalyticOnNhd ℂ
      (fun p : Sum ι ι → ℂ => regCarlsonTaylorSeries A
        (fun n => iteratedDeriv n f A / n.factorial)
        (fun i => p (.inr i)) (fun i => p (.inl i)))
      {p : Sum ι ι → ℂ | ‖fun i => p (.inr i) - A‖ < R} := by sorry
