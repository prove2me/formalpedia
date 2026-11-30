-- Prove2me | Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
-- name    : SeveralComplexVariables.closedPolydiscWithRadii_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:03:56.330404+00:00
-- url     : https://prove2.me/theorems/5acbcfa7-7095-4434-ac97-d7ad6a61a04e
-- title:
--   Several Complex Variables: closed Polydisc With Radii const
-- statement:
--   Equal coordinate radii recover the original closed-polydisc definition.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L71-L72
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L71-L72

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

theorem SeveralComplexVariables.closedPolydiscWithRadii_const {ι : Type*} (c : ι → ℂ) (R : ℝ) :
    closedPolydiscWithRadii c (fun _ => R) = closedPolydisc c R := by sorry

attribute [defeq] SeveralComplexVariables.closedPolydiscWithRadii_const
