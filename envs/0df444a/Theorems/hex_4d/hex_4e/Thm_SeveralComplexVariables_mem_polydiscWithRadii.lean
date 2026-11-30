-- Prove2me | Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
-- name    : SeveralComplexVariables.mem_polydiscWithRadii
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:03:32.851128+00:00
-- url     : https://prove2.me/theorems/4d4ee706-8857-4e7f-a4b1-c36aa20c18c3
-- title:
--   Several Complex Variables: mem polydisc With Radii
-- statement:
--   Membership in a polydisc is a coordinatewise strict distance bound.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L43-L45
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L43-L45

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

theorem SeveralComplexVariables.mem_polydiscWithRadii {ι : Type*} {c z : ι → ℂ} {r : ι → ℝ} :
    z ∈ polydiscWithRadii c r ↔ ∀ i, dist (z i) (c i) < r i := by sorry
