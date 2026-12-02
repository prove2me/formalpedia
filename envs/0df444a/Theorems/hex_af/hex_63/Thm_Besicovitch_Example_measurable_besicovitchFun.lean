-- Prove2me | Theorems.hex_af.hex_63.Thm_Besicovitch_Example_measurable_besicovitchFun
-- name    : Besicovitch.Example.measurable_besicovitchFun
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:01:01.531706+00:00
-- url     : https://prove2.me/theorems/af63070c-eb9e-5afd-8f82-f0db5c4d32a3
-- title:
--   Example: measurable besicovitch Fun
-- statement:
--   The Example construction uses the measurable besicovitch Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Measurable.lean#L36-L43
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Measurable.lean#L36-L43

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

theorem Besicovitch.Example.measurable_besicovitchFun : Measurable besicovitchFun := by sorry
