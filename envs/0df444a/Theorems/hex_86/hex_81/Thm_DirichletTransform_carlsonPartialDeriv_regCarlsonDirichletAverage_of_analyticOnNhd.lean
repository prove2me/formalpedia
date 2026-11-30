-- Prove2me | Theorems.hex_86.hex_81.Thm_DirichletTransform_carlsonPartialDeriv_regCarlsonDirichletAverage_of_analyticOnNhd
-- name    : DirichletTransform.carlsonPartialDeriv_regCarlsonDirichletAverage_of_analyticOnNhd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:52:06.816906+00:00
-- url     : https://prove2.me/theorems/86814e26-3eb8-580b-bec3-f16cec295798
-- title:
--   Dirichlet Transform: carlson Partial Deriv reg Carlson Dirichlet Average of analytic On Nhd
-- statement:
--   **Carlson 5.3-2, first-order form.** For a function holomorphic on a convex node domain,
--   differentiation with respect to node `i` raises the corresponding Dirichlet parameter.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Associated/Deriv.lean#L180-L191
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Associated/Deriv.lean#L180-L191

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

theorem DirichletTransform.carlsonPartialDeriv_regCarlsonDirichletAverage_of_analyticOnNhd
    {Ω : Set ℂ} (hΩopen : IsOpen Ω) (hΩconv : Convex ℝ Ω)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω)
    {b z : ι → ℂ} (hb : b ∈ mvBetaConvergent) (hz : Set.range z ⊆ Ω)
    (i : ι) :
    carlsonPartialDeriv i (fun w => regCarlsonDirichletAverage b w f) z =
      b i * regCarlsonDirichletAverage (addDirichletUnit b i) z (deriv f) := by sorry
