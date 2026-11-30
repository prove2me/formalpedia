-- Prove2me | Theorems.hex_b8.hex_c2.Thm_SeveralComplexVariables_torusMap_mem_closedPolydisc
-- name    : SeveralComplexVariables.torusMap_mem_closedPolydisc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:01.72964+00:00
-- url     : https://prove2.me/theorems/b8c21060-deb1-4752-a3c1-822588d15e6e
-- title:
--   Several Complex Variables: torus Map mem closed Polydisc
-- statement:
--   The standard torus with nonnegative radius lies in its associated closed polydisc.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L146-L149
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L146-L149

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

theorem SeveralComplexVariables.torusMap_mem_closedPolydisc {n : ℕ} {c : Fin n → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (θ : Fin n → ℝ) : torusMap c (fun _ => R) θ ∈ closedPolydisc c R := by sorry
