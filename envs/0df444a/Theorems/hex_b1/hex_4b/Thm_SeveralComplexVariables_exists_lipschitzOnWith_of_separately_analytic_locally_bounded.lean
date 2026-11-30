-- Prove2me | Theorems.hex_b1.hex_4b.Thm_SeveralComplexVariables_exists_lipschitzOnWith_of_separately_analytic_locally_bounded
-- name    : SeveralComplexVariables.exists_lipschitzOnWith_of_separately_analytic_locally_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:07:11.529971+00:00
-- url     : https://prove2.me/theorems/b14b2627-9e23-595f-9f5e-b97c8132debc
-- title:
--   Several Complex Variables: exists lipschitz On With of separately analytic locally bounded
-- statement:
--   Local bounds and separate holomorphy give a Lipschitz neighborhood of each point.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/LocallyBounded.lean#L108-L129
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/LocallyBounded.lean#L108-L129

module
public import Definitions.hex_ff.hex_27.Def_SeveralComplexVariables_CauchyEstimates
public import Mathlib.Analysis.Calculus.MeanValue
public import Definitions.hex_c0.hex_f5.Def_SeveralComplexVariables_LocallyBounded
set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function Metric Set
open scoped Classical NNReal Topology
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem SeveralComplexVariables.exists_lipschitzOnWith_of_separately_analytic_locally_bounded
    {U : Set (ι → ℂ)} {f : (ι → ℂ) → F} (hU : IsOpen U)
    (hf : ∀ z ∈ U, ∀ i, AnalyticAt ℂ (fun w => f (update z i w)) (z i))
    {c : ι → ℂ} (hc : c ∈ U) (hb : ∃ M : ℝ, ∀ᶠ z in 𝓝 c, ‖f z‖ ≤ M) :
    ∃ r > 0, ∃ C : ℝ≥0, LipschitzOnWith C f (closedBall c r) := by sorry
