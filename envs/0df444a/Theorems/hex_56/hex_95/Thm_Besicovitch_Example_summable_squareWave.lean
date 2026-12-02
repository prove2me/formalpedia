-- Prove2me | Theorems.hex_56.hex_95.Thm_Besicovitch_Example_summable_squareWave
-- name    : Besicovitch.Example.summable_squareWave
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:56:52.987275+00:00
-- url     : https://prove2.me/theorems/5695c595-c059-5618-9423-b8236ff132a9
-- title:
--   Example: summable square Wave
-- statement:
--   The Example construction uses the summable square Wave property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Graph.lean#L179-L182
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Graph.lean#L179-L182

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

theorem Besicovitch.Example.summable_squareWave (x : ℝ) : Summable fun n : ℕ ↦ squareWave (n + 1) x := by sorry
