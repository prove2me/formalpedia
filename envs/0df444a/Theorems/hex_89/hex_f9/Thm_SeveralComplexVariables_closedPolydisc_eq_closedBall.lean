-- Prove2me | Theorems.hex_89.hex_f9.Thm_SeveralComplexVariables_closedPolydisc_eq_closedBall
-- name    : SeveralComplexVariables.closedPolydisc_eq_closedBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:04:51.053409+00:00
-- url     : https://prove2.me/theorems/89f9857f-cf7d-5ff8-b6c2-2ca7ce85a93c
-- title:
--   Several Complex Variables: closed Polydisc eq closed Ball
-- statement:
--   An equal-radius closed polydisc is the closed ball for the supremum norm.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L141-L143
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L141-L143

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

theorem SeveralComplexVariables.closedPolydisc_eq_closedBall {n : ℕ} {c : Fin n → ℂ} {R : ℝ} (hR : 0 ≤ R) :
    closedPolydisc c R = closedBall c R := by sorry
