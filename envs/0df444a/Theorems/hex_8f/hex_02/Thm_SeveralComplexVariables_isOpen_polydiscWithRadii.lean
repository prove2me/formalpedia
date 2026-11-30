-- Prove2me | Theorems.hex_8f.hex_02.Thm_SeveralComplexVariables_isOpen_polydiscWithRadii
-- name    : SeveralComplexVariables.isOpen_polydiscWithRadii
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:24:26.183043+00:00
-- url     : https://prove2.me/theorems/8f022431-6f54-4eb4-b372-0424cd707481
-- title:
--   Several Complex Variables: is Open polydisc With Radii
-- statement:
--   A finite-dimensional polydisc is open.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L53-L56
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L53-L56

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

theorem SeveralComplexVariables.isOpen_polydiscWithRadii {ι : Type*} [Finite ι] (c : ι → ℂ) (r : ι → ℝ) :
    IsOpen (polydiscWithRadii c r) := by sorry
