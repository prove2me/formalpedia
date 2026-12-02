-- Prove2me | Theorems.hex_a1.hex_9f.Thm_Besicovitch_Example_cellIndex_sub_le
-- name    : Besicovitch.Example.cellIndex_sub_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:56:50.834925+00:00
-- url     : https://prove2.me/theorems/a19f6746-2512-5249-aa2e-13e79985ffa6
-- title:
--   Example: cell Index sub le
-- statement:
--   Points less than a cell length apart lie in the same or in adjacent cells.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Graph.lean#L138-L153
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Graph.lean#L138-L153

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

theorem Besicovitch.Example.cellIndex_sub_le {n : ℕ} {x y : ℝ} (h : |x - y| < cellLength n) :
    |cellIndex n x - cellIndex n y| ≤ 1 := by sorry
