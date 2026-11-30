-- Prove2me | Theorems.hex_58.hex_ee.Thm_SeveralComplexVariables_continuous_torusMap
-- name    : SeveralComplexVariables.continuous_torusMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:04:57.25838+00:00
-- url     : https://prove2.me/theorems/58eefb70-a22f-481e-9271-93197e9972a2
-- title:
--   Several Complex Variables: continuous torus Map
-- statement:
--   The standard equal-radius torus parametrization is continuous.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L164-L168
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L164-L168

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

theorem SeveralComplexVariables.continuous_torusMap {n : ℕ} (c : Fin n → ℂ) (R : ℝ) :
    Continuous (torusMap c (fun _ => R)) := by sorry
