-- Prove2me | Theorems.hex_ae.hex_b7.Thm_DirichletTransform_analyticOnNhd_regDirichletIntegral_kernel_joint
-- name    : DirichletTransform.analyticOnNhd_regDirichletIntegral_kernel_joint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:15:12.233054+00:00
-- url     : https://prove2.me/theorems/aeb7b564-a983-4bf6-a295-e37ba79b9581
-- title:
--   Dirichlet Transform: analytic On Nhd reg Dirichlet Integral kernel joint
-- statement:
--   Joint holomorphy in the native Dirichlet parameters and all auxiliary variables.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Complex/Parametric.lean#L145-L201
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Complex/Parametric.lean#L145-L201

module
public import Definitions.hex_08.hex_26.Def_Dirichlet_Complex_Analytic
public import Definitions.hex_c0.hex_f5.Def_SeveralComplexVariables_LocallyBounded
public import Definitions.hex_7a.hex_3b.Def_Dirichlet_Complex_Parametric
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Set Metric
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem DirichletTransform.analyticOnNhd_regDirichletIntegral_kernel_joint
    {U : Set (κ → ℂ)} (hU : IsOpen U) {W : Set ((κ → ℂ) × (ι → ℂ))}
    {H : ((κ → ℂ) × (ι → ℂ)) → ℂ} (hH : AnalyticOnNhd ℂ H W)
    (hW : ∀ z ∈ U, ∀ u ∈ Convexity.StdSimplex.coordinateSet ℝ ι,
      (z, fun i => (u i : ℂ)) ∈ W) :
    AnalyticOnNhd ℂ (fun p : (ι → ℂ) × (κ → ℂ) =>
      regDirichletIntegral p.1 (fun u => H (p.2, fun i => (u i : ℂ))))
      (mvBetaConvergent ×ˢ U) := by sorry
