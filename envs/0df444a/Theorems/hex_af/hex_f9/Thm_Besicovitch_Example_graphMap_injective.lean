-- Prove2me | Theorems.hex_af.hex_f9.Thm_Besicovitch_Example_graphMap_injective
-- name    : Besicovitch.Example.graphMap_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:59:43.990286+00:00
-- url     : https://prove2.me/theorems/aff99577-abb8-5354-b618-4bbc91b1c2a4
-- title:
--   Example: graph Map injective
-- statement:
--   The Example construction uses the graph Map injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Plane.lean#L46-L47
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Plane.lean#L46-L47

module
public import Definitions.hex_ee.hex_d3.Def_Besicovitch_Example_Graph
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_2b.hex_9d.Def_Besicovitch_Example_Plane
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example

theorem Besicovitch.Example.graphMap_injective : Function.Injective graphMap := by sorry
