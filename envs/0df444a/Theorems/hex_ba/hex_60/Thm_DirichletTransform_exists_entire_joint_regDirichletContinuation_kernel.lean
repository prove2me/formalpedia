-- Prove2me | Theorems.hex_ba.hex_60.Thm_DirichletTransform_exists_entire_joint_regDirichletContinuation_kernel
-- name    : DirichletTransform.exists_entire_joint_regDirichletContinuation_kernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:52:49.524344+00:00
-- url     : https://prove2.me/theorems/ba60ce3b-9caa-4b0c-ae19-a9e06711f73c
-- title:
--   Dirichlet Transform: exists entire joint reg Dirichlet Continuation kernel
-- statement:
--   The finite shift constructions glue to a continuation entire in the Dirichlet
--   parameters and jointly holomorphic with the auxiliary parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform/Parametric.lean#L268-L313
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform/Parametric.lean#L268-L313

module
public import Definitions.hex_d1.hex_b5.Def_Dirichlet_Transform
public import Definitions.hex_7a.hex_3b.Def_Dirichlet_Complex_Parametric
public import Definitions.hex_61.hex_b8.Def_Dirichlet_Transform_Parametric
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter Metric
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem DirichletTransform.exists_entire_joint_regDirichletContinuation_kernel
    {U : Set (κ → ℂ)} (hU : IsOpen U)
    {W : Set ((κ → ℂ) × (ι → ℂ))} (hWo : IsOpen W)
    {H : ((κ → ℂ) × (ι → ℂ)) → ℂ} (hH : AnalyticOnNhd ℂ H W)
    (hW : ∀ z ∈ U, ∀ u ∈ Convexity.StdSimplex.coordinateSet ℝ ι,
      (z, fun i => (u i : ℂ)) ∈ W) :
    ∃ F : ((ι → ℂ) × (κ → ℂ)) → ℂ,
      AnalyticOnNhd ℂ F (univ ×ˢ U) ∧
      ∀ z ∈ U, Set.EqOn (fun b => F (b, z))
        (fun b => regDirichletIntegral b (fun u => H (z, fun i => (u i : ℂ)))) mvBetaConvergent := by sorry
