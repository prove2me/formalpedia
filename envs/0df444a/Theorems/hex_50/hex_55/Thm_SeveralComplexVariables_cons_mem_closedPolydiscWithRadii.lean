-- Prove2me | Theorems.hex_50.hex_55.Thm_SeveralComplexVariables_cons_mem_closedPolydiscWithRadii
-- name    : SeveralComplexVariables.cons_mem_closedPolydiscWithRadii
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:04:48.844508+00:00
-- url     : https://prove2.me/theorems/50556550-9ed5-55ed-a9dc-09a87fdeed0d
-- title:
--   Several Complex Variables: cons mem closed Polydisc With Radii
-- statement:
--   Membership of a coordinate and the tail gives membership of the full polydisc.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L123-L132
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L123-L132

module
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Definitions.hex_a0.hex_e4.Def_SeveralComplexVariables_Polydisc
set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem SeveralComplexVariables.cons_mem_closedPolydiscWithRadii {n : ℕ} {c : Fin (n + 1) → ℂ}
    {r : Fin (n + 1) → ℝ} {x : ℂ} {y : Fin n → ℂ}
    (hx : x ∈ closedBall (c 0) (r 0))
    (hy : y ∈ closedPolydiscWithRadii (c ∘ Fin.succ) (r ∘ Fin.succ)) :
    Fin.cons x y ∈ closedPolydiscWithRadii c r := by sorry
