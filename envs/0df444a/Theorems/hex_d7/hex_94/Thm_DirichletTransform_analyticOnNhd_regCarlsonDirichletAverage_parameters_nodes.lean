-- Prove2me | Theorems.hex_d7.hex_94.Thm_DirichletTransform_analyticOnNhd_regCarlsonDirichletAverage_parameters_nodes
-- name    : DirichletTransform.analyticOnNhd_regCarlsonDirichletAverage_parameters_nodes
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:19:41.766056+00:00
-- url     : https://prove2.me/theorems/d79416e8-a5e2-5a08-a167-4086da319cdb
-- title:
--   Dirichlet Transform: analytic On Nhd reg Carlson Dirichlet Average parameters nodes
-- statement:
--   **Carlson 5.3-3, joint form.** Separate analyticity and a local integral bound give
--   joint analyticity by the locally bounded Osgood theorem.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Associated/Analytic.lean#L203-L254
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Associated/Analytic.lean#L203-L254

module
public import Definitions.hex_3a.hex_81.Def_Dirichlet_Average_Associated_Deriv
public import Definitions.hex_c0.hex_f5.Def_SeveralComplexVariables_LocallyBounded
public import Definitions.hex_2a.hex_54.Def_Dirichlet_Average_Associated_Analytic
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.analyticOnNhd_regCarlsonDirichletAverage_parameters_nodes
    {Ω : Set ℂ} (hΩopen : IsOpen Ω) (hΩconv : Convex ℝ Ω)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω) :
    AnalyticOnNhd ℂ
      (fun p : (ι → ℂ) × (ι → ℂ) => regCarlsonDirichletAverage p.1 p.2 f)
      {p | p.1 ∈ mvBetaConvergent ∧ Set.range p.2 ⊆ Ω} := by sorry
