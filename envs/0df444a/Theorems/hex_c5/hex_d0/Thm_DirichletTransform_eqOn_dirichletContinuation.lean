-- Prove2me | Theorems.hex_c5.hex_d0.Thm_DirichletTransform_eqOn_dirichletContinuation
-- name    : DirichletTransform.eqOn_dirichletContinuation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:57:35.14658+00:00
-- url     : https://prove2.me/theorems/c5d01170-735b-57ce-b459-281cdb96ef7a
-- title:
--   Dirichlet Transform: eq On dirichlet Continuation
-- statement:
--   Two analytic continuations to a Dirichlet convergence region that agree on the ordinary
--   convergence region agree everywhere on the continuation region.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform.lean#L168-L190
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform.lean#L168-L190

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

theorem DirichletTransform.eqOn_dirichletContinuation {N : ℕ} {F G : (ι → ℂ) → ℂ}
    (hF : AnalyticOn ℂ F (dirichletConvergenceRegion N))
    (hG : AnalyticOn ℂ G (dirichletConvergenceRegion N))
    (hEq : EqOn F G mvBetaConvergent) :
    EqOn F G (dirichletConvergenceRegion N) := by sorry
