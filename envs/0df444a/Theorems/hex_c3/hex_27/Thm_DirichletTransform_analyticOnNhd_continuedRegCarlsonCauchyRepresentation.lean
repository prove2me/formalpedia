-- Prove2me | Theorems.hex_c3.hex_27.Thm_DirichletTransform_analyticOnNhd_continuedRegCarlsonCauchyRepresentation
-- name    : DirichletTransform.analyticOnNhd_continuedRegCarlsonCauchyRepresentation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:49:00.750223+00:00
-- url     : https://prove2.me/theorems/c3274ac1-077e-5630-8f54-140e4b9dec7a
-- title:
--   Dirichlet Transform: analytic On Nhd continued Reg Carlson Cauchy Representation
-- statement:
--   The continued contour expression is jointly holomorphic in all complex
--   Dirichlet parameters and interior nodes. Boundary continuity of `f` suffices.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/CauchyContinuation.lean#L49-L71
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/CauchyContinuation.lean#L49-L71

module
public import Definitions.hex_e9.hex_0f.Def_Dirichlet_Average_ResolventContinuation
public import Definitions.hex_66.hex_33.Def_Dirichlet_Average_HolomorphicDomain
public import Definitions.hex_00.hex_be.Def_SeveralComplexVariables_ContourIntegral
public import Definitions.hex_c1.hex_3a.Def_Dirichlet_Average_CauchyContinuation
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Set Metric
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.analyticOnNhd_continuedRegCarlsonCauchyRepresentation (n : ℕ)
    {c : ℂ} {R : ℝ} (hR : 0 ≤ R) {f : ℂ → ℂ}
    (hf : ContinuousOn f (sphere c R)) :
    AnalyticOnNhd ℂ
      (fun p : (ι → ℂ) × (ι → ℂ) =>
        continuedRegCarlsonCauchyRepresentation n p.1 p.2 c R f)
      {p | Set.range p.2 ⊆ ball c R} := by sorry
