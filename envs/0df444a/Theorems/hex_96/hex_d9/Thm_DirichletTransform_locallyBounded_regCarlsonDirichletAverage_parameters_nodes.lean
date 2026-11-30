-- Prove2me | Theorems.hex_96.hex_d9.Thm_DirichletTransform_locallyBounded_regCarlsonDirichletAverage_parameters_nodes
-- name    : DirichletTransform.locallyBounded_regCarlsonDirichletAverage_parameters_nodes
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:41:25.064633+00:00
-- url     : https://prove2.me/theorems/96d9e70d-6eab-55f9-b001-da21d0221300
-- title:
--   Dirichlet Transform: locally Bounded reg Carlson Dirichlet Average parameters nodes
-- statement:
--   A common integrable Dirichlet majorant bounds the average near each parameter and
--   node vector. No continuity of the density at the simplex boundary is required.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Associated/Analytic.lean#L130-L199
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Associated/Analytic.lean#L130-L199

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

theorem DirichletTransform.locallyBounded_regCarlsonDirichletAverage_parameters_nodes
    {Ω : Set ℂ} (hΩopen : IsOpen Ω) (hΩconv : Convex ℝ Ω)
    {f : ℂ → ℂ} (hf : ContinuousOn f Ω) {p : (ι → ℂ) × (ι → ℂ)}
    (hb : p.1 ∈ mvBetaConvergent) (hz : Set.range p.2 ⊆ Ω) :
    ∃ M : ℝ, ∀ᶠ q : (ι → ℂ) × (ι → ℂ) in nhds p,
      ‖regCarlsonDirichletAverage q.1 q.2 f‖ ≤ M := by sorry
