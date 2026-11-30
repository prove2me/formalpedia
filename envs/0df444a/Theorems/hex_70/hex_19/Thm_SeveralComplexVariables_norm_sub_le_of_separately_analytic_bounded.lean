-- Prove2me | Theorems.hex_70.hex_19.Thm_SeveralComplexVariables_norm_sub_le_of_separately_analytic_bounded
-- name    : SeveralComplexVariables.norm_sub_le_of_separately_analytic_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:02:14.370977+00:00
-- url     : https://prove2.me/theorems/70190b74-f2e5-4f90-8a45-b487c57114f2
-- title:
--   Several Complex Variables: norm sub le of separately analytic bounded
-- statement:
--   A bounded separately holomorphic map is jointly Lipschitz on a smaller polydisc.
--   The constant is explicit and uniform over families with the same bound.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/LocallyBounded.lean#L67-L105
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/LocallyBounded.lean#L67-L105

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

theorem SeveralComplexVariables.norm_sub_le_of_separately_analytic_bounded {f : (ι → ℂ) → F}
    {c : ι → ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : ∀ z ∈ closedBall c (2 * r), ∀ i,
      AnalyticAt ℂ (fun w => f (update z i w)) (z i))
    (hM : ∀ z ∈ closedBall c (2 * r), ‖f z‖ ≤ M)
    {x y : ι → ℂ} (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r) :
    ‖f y - f x‖ ≤ (Fintype.card ι : ℝ) * (M / r) * ‖y - x‖ := by sorry
