-- Prove2me | Theorems.hex_92.hex_d3.Thm_Besicovitch_Example_lipschitz_strip_lt
-- name    : Besicovitch.Example.lipschitz_strip_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:03:22.60163+00:00
-- url     : https://prove2.me/theorems/92d3e926-18e6-5a1e-be52-d40275637284
-- title:
--   Example: lipschitz strip lt
-- statement:
--   The Lipschitz bound across a strip of width `2 * margin` is below the jump
--   `cellLength n / n`.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Avoid.lean#L57-L66
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Avoid.lean#L57-L66

module
public import Definitions.hex_2b.hex_9d.Def_Besicovitch_Example_Plane
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Definitions.hex_0c.hex_10.Def_Besicovitch_Example_Avoid
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Set
open scoped NNReal
open Besicovitch Besicovitch.Example

theorem Besicovitch.Example.lipschitz_strip_lt {L : ℝ} (hL : 0 ≤ L) {n : ℕ} (hn : 1 ≤ n) :
    L * (2 * margin L n) < cellLength n / n := by sorry
