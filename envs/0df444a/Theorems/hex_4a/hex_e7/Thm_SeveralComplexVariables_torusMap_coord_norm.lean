-- Prove2me | Theorems.hex_4a.hex_e7.Thm_SeveralComplexVariables_torusMap_coord_norm
-- name    : SeveralComplexVariables.torusMap_coord_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:56.722338+00:00
-- url     : https://prove2.me/theorems/4ae795b0-e959-5805-b056-a9c8a85148c0
-- title:
--   Several Complex Variables: torus Map coord norm
-- statement:
--   Every coordinate of the standard equal-radius torus has the prescribed distance from its
--   center.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L176-L179
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L176-L179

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

theorem SeveralComplexVariables.torusMap_coord_norm {n : ℕ} {c : Fin n → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (θ : Fin n → ℝ) (i : Fin n) :
    ‖torusMap c (fun _ => R) θ i - c i‖ = R := by sorry
