-- Prove2me | Theorems.hex_7a.hex_93.Thm_Besicovitch_Example_measurable_squareWave
-- name    : Besicovitch.Example.measurable_squareWave
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:59:58.795447+00:00
-- url     : https://prove2.me/theorems/7a93e7f1-ebd4-5d02-857c-2ae6ae32d341
-- title:
--   Example: measurable square Wave
-- statement:
--   The Example construction uses the measurable square Wave property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Measurable.lean#L31-L34
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Measurable.lean#L31-L34

module
public import Definitions.hex_ee.hex_d3.Def_Besicovitch_Example_Graph
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Function.Floor
public import Definitions.hex_f2.hex_f9.Def_Besicovitch_Example_Measurable
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter Topology
open Besicovitch Besicovitch.Example

theorem Besicovitch.Example.measurable_squareWave (n : ℕ) : Measurable (squareWave n) := by sorry
