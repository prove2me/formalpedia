-- Prove2me | Theorems.hex_b6.hex_67.Thm_DirichletTransform_analyticOnNhd_eq_of_eqOn_realDirichletDomain
-- name    : DirichletTransform.analyticOnNhd_eq_of_eqOn_realDirichletDomain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:46:28.87825+00:00
-- url     : https://prove2.me/theorems/b667995c-d532-5a33-b0b8-99d63a0cf46b
-- title:
--   Dirichlet Transform: analytic On Nhd eq of eq On real Dirichlet Domain
-- statement:
--   Two entire candidates which agree for every strictly positive real Dirichlet parameter
--   agree globally.  This is the uniqueness principle used to lift probability identities without
--   first proving them on the full complex convergence region.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Continuation.lean#L95-L102
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Continuation.lean#L95-L102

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

theorem DirichletTransform.analyticOnNhd_eq_of_eqOn_realDirichletDomain
    {G H : (ι → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G Set.univ)
    (hH : AnalyticOnNhd ℂ H Set.univ)
    (hEq : ∀ b : ι → ℝ, b ∈ mvRealBetaDomain →
      G (fun i ↦ (b i : ℂ)) = H (fun i ↦ (b i : ℂ))) : G = H := by sorry
