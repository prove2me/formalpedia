-- Prove2me | Theorems.hex_60.hex_2e.Thm_DirichletTransform_carlsonPartialDeriv_carlsonDirichletAverage_of_analyticOnNhd
-- name    : DirichletTransform.carlsonPartialDeriv_carlsonDirichletAverage_of_analyticOnNhd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:17:38.333378+00:00
-- url     : https://prove2.me/theorems/602e9053-6013-4a79-a1f5-1b6a005e1561
-- title:
--   Dirichlet Transform: carlson Partial Deriv carlson Dirichlet Average of analytic On Nhd
-- statement:
--   The unregularized coordinate derivative on a convex domain of holomorphy.
--   Unlike the globally bounded derivative specialization, this applies to general holomorphic
--   kernels, including exponentials and powers on their branch domains.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Associated/Deriv.lean#L324-L347
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Associated/Deriv.lean#L324-L347

module
public import Definitions.hex_f9.hex_5e.Def_Dirichlet_Average_Associated_Relations
public import Definitions.hex_f0.hex_e2.Def_Dirichlet_Average_DifferentialOperators
public import Definitions.hex_08.hex_26.Def_Dirichlet_Complex_Analytic
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Definitions.hex_3a.hex_81.Def_Dirichlet_Average_Associated_Deriv
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonPartialDeriv_carlsonDirichletAverage_of_analyticOnNhd
    {Ω : Set ℂ} (hΩopen : IsOpen Ω) (hΩconv : Convex ℝ Ω)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω)
    {b z : ι → ℂ} (hb : b ∈ mvBetaConvergent) (hz : Set.range z ⊆ Ω) (i : ι) :
    carlsonPartialDeriv i (fun z => carlsonDirichletAverage b z f) z =
      (b i / ∑ j, b j) *
        carlsonDirichletAverage (addDirichletUnit b i) z (deriv f) := by sorry
