-- Prove2me | Theorems.hex_b4.hex_f8.Thm_Besicovitch_Example_image_subset_graphMap_image
-- name    : Besicovitch.Example.image_subset_graphMap_image
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:02:10.718304+00:00
-- url     : https://prove2.me/theorems/b4f84e7e-4488-5732-b3db-b9582287a8ac
-- title:
--   Example: image subset graph Map image
-- statement:
--   The curve over a set of its preimage of `Π` lies in the graph over the first coordinates.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Reduction.lean#L89-L93
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Reduction.lean#L89-L93

module
public import Definitions.hex_7d.hex_66.Def_Besicovitch_Example_Hull
public import Definitions.hex_f2.hex_f9.Def_Besicovitch_Example_Measurable
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Function.Jacobian
public import Definitions.hex_ec.hex_16.Def_Besicovitch_Example_Reduction
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example

theorem Besicovitch.Example.image_subset_graphMap_image {f : ℝ → Plane} {S : Set ℝ}
    (hS : S ⊆ f ⁻¹' besicovitchSet) :
    f '' S ⊆ graphMap '' ((fun t ↦ f t 0) '' S) := by sorry
