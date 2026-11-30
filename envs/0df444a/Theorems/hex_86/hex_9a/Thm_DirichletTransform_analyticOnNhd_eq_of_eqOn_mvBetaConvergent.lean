-- Prove2me | Theorems.hex_86.hex_9a.Thm_DirichletTransform_analyticOnNhd_eq_of_eqOn_mvBetaConvergent
-- name    : DirichletTransform.analyticOnNhd_eq_of_eqOn_mvBetaConvergent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:53:40.370816+00:00
-- url     : https://prove2.me/theorems/869a3942-0c5f-5bd4-a49c-b6959584a08d
-- title:
--   Dirichlet Transform: analytic On Nhd eq of eq On mv Beta Convergent
-- statement:
--   Two entire functions of the Dirichlet parameters that agree throughout the ordinary
--   convergence region agree everywhere.  This is the common continuation step for the identities
--   proved from Carlson's native integral.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Continuation.lean#L72-L82
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Continuation.lean#L72-L82

module
public import Definitions.hex_d1.hex_b5.Def_Dirichlet_Transform
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
public import Definitions.hex_cd.hex_ca.Def_Dirichlet_Average_Bridge
public import Definitions.hex_1a.hex_b3.Def_SeveralComplexVariables_AnalyticUniqueness
public import Mathlib.Analysis.Analytic.Uniqueness
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.analyticOnNhd_eq_of_eqOn_mvBetaConvergent
    {G H : (ι → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G Set.univ)
    (hH : AnalyticOnNhd ℂ H Set.univ) (hEq : Set.EqOn G H mvBetaConvergent) :
    G = H := by sorry
