-- Prove2me | Theorems.hex_7b.hex_71.Thm_DirichletTransform_analyticOnNhd_complexSimplexTangentDeriv
-- name    : DirichletTransform.analyticOnNhd_complexSimplexTangentDeriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:02:24.602546+00:00
-- url     : https://prove2.me/theorems/7b71c9fd-9d8d-5408-9e8c-1d35d1ddb192
-- title:
--   Dirichlet Transform: analytic On Nhd complex Simplex Tangent Deriv
-- statement:
--   Complex tangential differentiation preserves joint analyticity.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform/Parametric.lean#L29-L35
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform/Parametric.lean#L29-L35

module
public import Definitions.hex_d1.hex_b5.Def_Dirichlet_Transform
public import Definitions.hex_7a.hex_3b.Def_Dirichlet_Complex_Parametric
public import Definitions.hex_61.hex_b8.Def_Dirichlet_Transform_Parametric
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter Metric
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem DirichletTransform.analyticOnNhd_complexSimplexTangentDeriv
    {W : Set ((κ → ℂ) × (ι → ℂ))} {H : ((κ → ℂ) × (ι → ℂ)) → ℂ}
    (hH : AnalyticOnNhd ℂ H W) (j i : ι) :
    AnalyticOnNhd ℂ (complexSimplexTangentDeriv j i H) W := by sorry
