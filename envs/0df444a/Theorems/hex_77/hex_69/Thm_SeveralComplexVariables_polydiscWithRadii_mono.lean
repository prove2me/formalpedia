-- Prove2me | Theorems.hex_77.hex_69.Thm_SeveralComplexVariables_polydiscWithRadii_mono
-- name    : SeveralComplexVariables.polydiscWithRadii_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:12:05.862104+00:00
-- url     : https://prove2.me/theorems/7769bf53-1aaf-4e9f-aed1-9789de27ed34
-- title:
--   Several Complex Variables: polydisc With Radii mono
-- statement:
--   Enlarging every radius enlarges the polydisc.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L80-L83
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L80-L83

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

theorem SeveralComplexVariables.polydiscWithRadii_mono {ι : Type*} (c : ι → ℂ) {r s : ι → ℝ}
    (hrs : ∀ i, r i ≤ s i) : polydiscWithRadii c r ⊆ polydiscWithRadii c s := by sorry
