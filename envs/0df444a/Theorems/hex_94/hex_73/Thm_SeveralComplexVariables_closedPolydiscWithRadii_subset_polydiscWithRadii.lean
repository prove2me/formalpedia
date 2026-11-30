-- Prove2me | Theorems.hex_94.hex_73.Thm_SeveralComplexVariables_closedPolydiscWithRadii_subset_polydiscWithRadii
-- name    : SeveralComplexVariables.closedPolydiscWithRadii_subset_polydiscWithRadii
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:12:06.327682+00:00
-- url     : https://prove2.me/theorems/9473e712-ab35-4511-860c-577771fe4ea8
-- title:
--   Several Complex Variables: closed Polydisc With Radii subset polydisc With Radii
-- statement:
--   Strictly smaller closed coordinate discs lie in the larger open polydisc.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L86-L90
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L86-L90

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

theorem SeveralComplexVariables.closedPolydiscWithRadii_subset_polydiscWithRadii {ι : Type*} (c : ι → ℂ)
    {r s : ι → ℝ} (hrs : ∀ i, r i < s i) :
    closedPolydiscWithRadii c r ⊆ polydiscWithRadii c s := by sorry
