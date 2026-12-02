-- Prove2me | Theorems.hex_b0.hex_dd.Thm_Besicovitch_Example_tsum_jumpHeight_tail_le
-- name    : Besicovitch.Example.tsum_jumpHeight_tail_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:57:01.213034+00:00
-- url     : https://prove2.me/theorems/b0dd3d23-d7ba-5b3c-9958-e1b8ff76be19
-- title:
--   Example: tsum jump Height tail le
-- statement:
--   The amplitudes beyond level `n` sum to at most `2 * cellLength (n+1) / (n+1)`.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Graph.lean#L191-L210
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Graph.lean#L191-L210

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

theorem Besicovitch.Example.tsum_jumpHeight_tail_le (n : ℕ) :
    ∑' m : ℕ, jumpHeight (n + 1 + m) ≤ 2 * cellLength (n + 1) / (n + 1) := by sorry
