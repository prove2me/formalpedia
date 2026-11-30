-- Prove2me | Theorems.hex_8e.hex_88.Thm_SeveralComplexVariables_mem_closedPolydisc
-- name    : SeveralComplexVariables.mem_closedPolydisc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:12:13.880185+00:00
-- url     : https://prove2.me/theorems/8e88284e-bc18-5afd-84bf-c978e70dc607
-- title:
--   Several Complex Variables: mem closed Polydisc
-- statement:
--   Membership in an equal-radius closed polydisc is coordinatewise membership in the
--   corresponding closed balls.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L136-L138
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L136-L138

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

theorem SeveralComplexVariables.mem_closedPolydisc {n : ℕ} {c z : Fin n → ℂ} {R : ℝ} :
    z ∈ closedPolydisc c R ↔ ∀ i, z i ∈ closedBall (c i) R := by sorry
