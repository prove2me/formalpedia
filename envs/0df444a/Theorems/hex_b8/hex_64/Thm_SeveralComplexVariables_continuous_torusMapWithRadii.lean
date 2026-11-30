-- Prove2me | Theorems.hex_b8.hex_64.Thm_SeveralComplexVariables_continuous_torusMapWithRadii
-- name    : SeveralComplexVariables.continuous_torusMapWithRadii
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:29:29.97057+00:00
-- url     : https://prove2.me/theorems/b8642cf2-dfd5-54ef-96ae-27760bdc9afe
-- title:
--   Several Complex Variables: continuous torus Map With Radii
-- statement:
--   The torus parametrization with separate coordinate radii is continuous.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L93-L98
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L93-L98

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

theorem SeveralComplexVariables.continuous_torusMapWithRadii {n : ℕ} (c : Fin n → ℂ) (r : Fin n → ℝ) :
    Continuous (torusMap c r) := by sorry
