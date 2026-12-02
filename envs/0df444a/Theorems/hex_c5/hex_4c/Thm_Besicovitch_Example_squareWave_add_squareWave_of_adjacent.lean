-- Prove2me | Theorems.hex_c5.hex_4c.Thm_Besicovitch_Example_squareWave_add_squareWave_of_adjacent
-- name    : Besicovitch.Example.squareWave_add_squareWave_of_adjacent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:56:43.718864+00:00
-- url     : https://prove2.me/theorems/c54c1df4-4472-56d2-8e66-cdb8f2f2ab21
-- title:
--   Example: square Wave add square Wave of adjacent
-- statement:
--   On adjacent cells the square waves have opposite signs.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Graph.lean#L121-L135
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Graph.lean#L121-L135

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Definitions.hex_ee.hex_d3.Def_Besicovitch_Example_Graph
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Finset
open Besicovitch Besicovitch.Example

theorem Besicovitch.Example.squareWave_add_squareWave_of_adjacent {n : ℕ} {x y : ℝ}
    (h : cellIndex n y = cellIndex n x + 1 ∨ cellIndex n x = cellIndex n y + 1) :
    squareWave n x + squareWave n y = 0 := by sorry
