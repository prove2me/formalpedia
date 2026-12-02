-- Prove2me | Theorems.hex_71.hex_9b.Thm_Besicovitch_Example_le_abs_besicovitchFun_sub
-- name    : Besicovitch.Example.le_abs_besicovitchFun_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:58:58.7885+00:00
-- url     : https://prove2.me/theorems/719b3d9a-c167-5064-a20c-7d1398a79b01
-- title:
--   Example: le abs besicovitch Fun sub
-- statement:
--   **(E2)** Across a level-`n` cell boundary, `g` jumps by at least `cellLength n / n`.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Graph.lean#L296-L359
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Graph.lean#L296-L359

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

theorem Besicovitch.Example.le_abs_besicovitchFun_sub {n : ℕ} (hn : 1 ≤ n) {x y : ℝ}
    (h : cellIndex n y = cellIndex n x + 1 ∨ cellIndex n x = cellIndex n y + 1) :
    cellLength n / n ≤ |besicovitchFun x - besicovitchFun y| := by sorry
