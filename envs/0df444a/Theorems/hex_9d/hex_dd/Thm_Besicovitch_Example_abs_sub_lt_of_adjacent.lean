-- Prove2me | Theorems.hex_9d.hex_dd.Thm_Besicovitch_Example_abs_sub_lt_of_adjacent
-- name    : Besicovitch.Example.abs_sub_lt_of_adjacent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:57:08.024277+00:00
-- url     : https://prove2.me/theorems/9ddd9538-6997-5d34-865f-2568b50f5643
-- title:
--   Example: abs sub lt of adjacent
-- statement:
--   Adjacent cells at level `n` are less than two cell lengths apart.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Graph.lean#L274-L293
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Graph.lean#L274-L293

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

theorem Besicovitch.Example.abs_sub_lt_of_adjacent {n : ℕ} {x y : ℝ}
    (h : cellIndex n y = cellIndex n x + 1 ∨ cellIndex n x = cellIndex n y + 1) :
    |x - y| < 2 * cellLength n := by sorry
