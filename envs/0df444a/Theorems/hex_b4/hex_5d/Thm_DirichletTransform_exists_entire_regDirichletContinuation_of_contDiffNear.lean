-- Prove2me | Theorems.hex_b4.hex_5d.Thm_DirichletTransform_exists_entire_regDirichletContinuation_of_contDiffNear
-- name    : DirichletTransform.exists_entire_regDirichletContinuation_of_contDiffNear
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:52:00.85468+00:00
-- url     : https://prove2.me/theorems/b45db360-5f33-4d47-87d3-d90104503478
-- title:
--   Dirichlet Transform: exists entire reg Dirichlet Continuation of cont Diff Near
-- statement:
--   If a simplex function has every finite order of differentiability on a neighborhood of
--   the simplex, its compatible finite-order regularized continuations glue to an entire function
--   of all Dirichlet parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform.lean#L550-L598
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform.lean#L550-L598

module
public import Definitions.hex_08.hex_26.Def_Dirichlet_Complex_Analytic
public import Definitions.hex_c9.hex_d0.Def_Dirichlet_Polynomial
public import Definitions.hex_c8.hex_6e.Def_StdSimplexMeasure_Smooth
public import Definitions.hex_26.hex_88.Def_Dirichlet_IntegrationByParts
public import Definitions.hex_43.hex_cd.Def_Pochhammer_IncompleteMellin
public import Mathlib.Analysis.Analytic.Uniqueness
public import Definitions.hex_d1.hex_b5.Def_Dirichlet_Transform
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory MeasureTheory.Measure Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.exists_entire_regDirichletContinuation_of_contDiffNear
    {f : (ι → ℝ) → ℂ} (hf : ∀ N, ContDiffNearStdSimplex N f) :
    ∃ F : (ι → ℂ) → ℂ,
      AnalyticOnNhd ℂ F Set.univ ∧
        Set.EqOn F (fun b ↦ regDirichletIntegral b f) mvBetaConvergent := by sorry
