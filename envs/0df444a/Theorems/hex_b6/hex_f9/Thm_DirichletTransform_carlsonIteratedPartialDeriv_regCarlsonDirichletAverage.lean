-- Prove2me | Theorems.hex_b6.hex_f9.Thm_DirichletTransform_carlsonIteratedPartialDeriv_regCarlsonDirichletAverage
-- name    : DirichletTransform.carlsonIteratedPartialDeriv_regCarlsonDirichletAverage
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:41:20.740056+00:00
-- url     : https://prove2.me/theorems/b6f98e8b-484e-538e-aa55-917feb9eafd2
-- title:
--   Dirichlet Transform: carlson Iterated Partial Deriv reg Carlson Dirichlet Average
-- statement:
--   **Carlson 5.3-2, regularized complex form.** Successive partial differentiation may be
--   taken under a Carlson average when the nodes lie in a convex domain of holomorphy.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Associated/Deriv.lean#L307-L319
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Associated/Deriv.lean#L307-L319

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

theorem DirichletTransform.carlsonIteratedPartialDeriv_regCarlsonDirichletAverage
    {Ω : Set ℂ} (hΩopen : IsOpen Ω) (hΩconv : Convex ℝ Ω)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω)
    {b z : ι → ℂ} (hb : b ∈ mvBetaConvergent) (hz : Set.range z ⊆ Ω)
    (is : List ι) :
    carlsonIteratedPartialDeriv is
        (fun w => regCarlsonDirichletAverage b w f) z =
      regDirichletIntegral b (fun u =>
        (is.map fun i => (u i : ℂ)).prod *
          iteratedDeriv is.length f (carlsonAffineForm z u)) := by sorry
