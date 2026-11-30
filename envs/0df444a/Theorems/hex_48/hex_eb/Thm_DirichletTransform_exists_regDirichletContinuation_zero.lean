-- Prove2me | Theorems.hex_48.hex_eb.Thm_DirichletTransform_exists_regDirichletContinuation_zero
-- name    : DirichletTransform.exists_regDirichletContinuation_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:08:22.149749+00:00
-- url     : https://prove2.me/theorems/48eb129b-3233-5ff6-aa9a-a90532ea8d41
-- title:
--   Dirichlet Transform: exists reg Dirichlet Continuation zero
-- statement:
--   At order zero, the native regularized Dirichlet integral itself supplies the analytic
--   function on the ordinary convergence region.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform.lean#L132-L138
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform.lean#L132-L138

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

theorem DirichletTransform.exists_regDirichletContinuation_zero {f : (ι → ℝ) → ℂ}
    (hf : ContDiffNearStdSimplex 0 f) :
    ∃ F : (ι → ℂ) → ℂ,
      AnalyticOn ℂ F (dirichletConvergenceRegion 0) ∧
        Set.EqOn F (fun b ↦ regDirichletIntegral b f) mvBetaConvergent := by sorry
