-- Prove2me | Theorems.hex_77.hex_c2.Thm_DirichletTransform_locallyBounded_regDirichletIntegral_kernel
-- name    : DirichletTransform.locallyBounded_regDirichletIntegral_kernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:13:50.299083+00:00
-- url     : https://prove2.me/theorems/77c297c8-a504-5785-96d9-09e321750e17
-- title:
--   Dirichlet Transform: locally Bounded reg Dirichlet Integral kernel
-- statement:
--   Compactness of the kernel and a common Dirichlet majorant give local boundedness
--   simultaneously in Dirichlet and auxiliary parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Complex/Parametric.lean#L87-L142
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Complex/Parametric.lean#L87-L142

module
public import Definitions.hex_08.hex_26.Def_Dirichlet_Complex_Analytic
public import Definitions.hex_c0.hex_f5.Def_SeveralComplexVariables_LocallyBounded
public import Definitions.hex_7a.hex_3b.Def_Dirichlet_Complex_Parametric
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Set Metric
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem DirichletTransform.locallyBounded_regDirichletIntegral_kernel
    {U : Set (κ → ℂ)} (hU : IsOpen U)
    {F : (κ → ℂ) → (ι → ℝ) → ℂ}
    (hF : ContinuousOn (fun p : (κ → ℂ) × (ι → ℝ) => F p.1 p.2)
      (U ×ˢ Convexity.StdSimplex.coordinateSet ℝ ι))
    {p : (ι → ℂ) × (κ → ℂ)} (hb : p.1 ∈ mvBetaConvergent) (hz : p.2 ∈ U) :
    ∃ M : ℝ, ∀ᶠ q in nhds p, ‖regDirichletIntegral q.1 (F q.2)‖ ≤ M := by sorry
