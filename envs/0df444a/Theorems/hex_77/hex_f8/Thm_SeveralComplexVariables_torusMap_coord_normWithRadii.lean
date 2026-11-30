-- Prove2me | Theorems.hex_77.hex_f8.Thm_SeveralComplexVariables_torusMap_coord_normWithRadii
-- name    : SeveralComplexVariables.torusMap_coord_normWithRadii
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:29:41.376492+00:00
-- url     : https://prove2.me/theorems/77f8130a-8e68-4a51-9a52-3c7015d2660d
-- title:
--   Several Complex Variables: torus Map coord norm With Radii
-- statement:
--   Each torus coordinate has the prescribed nonnegative radius.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L101-L104
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L101-L104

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

theorem SeveralComplexVariables.torusMap_coord_normWithRadii {n : ℕ} {c : Fin n → ℂ} {r : Fin n → ℝ}
    (hr : ∀ i, 0 ≤ r i) (θ : Fin n → ℝ) (i : Fin n) :
    ‖torusMap c r θ i - c i‖ = r i := by sorry
