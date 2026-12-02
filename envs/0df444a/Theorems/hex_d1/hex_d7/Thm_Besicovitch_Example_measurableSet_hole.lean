-- Prove2me | Theorems.hex_d1.hex_d7.Thm_Besicovitch_Example_measurableSet_hole
-- name    : Besicovitch.Example.measurableSet_hole
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:04:23.56215+00:00
-- url     : https://prove2.me/theorems/d1d783b3-c1f0-50ef-8c60-7b9d6a9d04ce
-- title:
--   Example: measurable Set hole
-- statement:
--   A hole is measurable.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Zero.lean#L55-L56
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Zero.lean#L55-L56

module
public import Definitions.hex_00.hex_2c.Def_Besicovitch_Example_Density
public import Definitions.hex_eb.hex_07.Def_Besicovitch_Example_Recursion
public import Mathlib.Analysis.PSeries
public import Definitions.hex_3b.hex_4e.Def_Besicovitch_Example_Zero
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example

theorem Besicovitch.Example.measurableSet_hole (L : ℝ) (m : ℕ) (k : ℤ) : MeasurableSet (hole L m k) := by sorry
