-- Prove2me | Theorems.hex_70.hex_fa.Thm_DirichletTransform_complexSimplexTangentDeriv_eq_real
-- name    : DirichletTransform.complexSimplexTangentDeriv_eq_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:14:38.308765+00:00
-- url     : https://prove2.me/theorems/70fa305e-6a9f-5998-a4ed-a083b3c4d613
-- title:
--   Dirichlet Transform: complex Simplex Tangent Deriv eq real
-- statement:
--   The complexified tangent derivative agrees with the real tangent derivative used
--   in the simplex integration-by-parts theorem.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform/Parametric.lean#L52-L73
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform/Parametric.lean#L52-L73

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

theorem DirichletTransform.complexSimplexTangentDeriv_eq_real
    {W : Set ((κ → ℂ) × (ι → ℂ))} {H : ((κ → ℂ) × (ι → ℂ)) → ℂ}
    (hH : AnalyticOnNhd ℂ H W) (z : κ → ℂ) {u : ι → ℝ}
    (hu : (z, fun i => (u i : ℂ)) ∈ W) (j i : ι) :
    complexSimplexTangentDeriv j i H (z, fun k => (u k : ℂ)) =
      stdSimplexTangentDeriv j i (fun v => H (z, fun k => (v k : ℂ))) u := by sorry
