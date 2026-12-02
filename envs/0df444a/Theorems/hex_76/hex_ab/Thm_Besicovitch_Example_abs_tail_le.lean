-- Prove2me | Theorems.hex_76.hex_ab.Thm_Besicovitch_Example_abs_tail_le
-- name    : Besicovitch.Example.abs_tail_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:56:30.277727+00:00
-- url     : https://prove2.me/theorems/76abe74d-9c57-597f-adc9-d724cee6a194
-- title:
--   Example: abs tail le
-- statement:
--   The tail beyond level `n` contributes at most `4 * cellLength (n+1) / (n+1)`.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Graph.lean#L240-L261
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Graph.lean#L240-L261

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

theorem Besicovitch.Example.abs_tail_le (n : ℕ) (x y : ℝ) :
    |∑' m : ℕ, (squareWave (n + 1 + m) x - squareWave (n + 1 + m) y)| ≤
      4 * cellLength (n + 1) / (n + 1) := by sorry
