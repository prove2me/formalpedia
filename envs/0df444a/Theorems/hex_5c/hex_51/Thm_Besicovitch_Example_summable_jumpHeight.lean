-- Prove2me | Theorems.hex_5c.hex_51.Thm_Besicovitch_Example_summable_jumpHeight
-- name    : Besicovitch.Example.summable_jumpHeight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:56:29.169479+00:00
-- url     : https://prove2.me/theorems/5c51f280-16ae-54cc-9231-89f877cd32e7
-- title:
--   Example: summable jump Height
-- statement:
--   The Example construction uses the summable jump Height property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Graph.lean#L184-L188
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Graph.lean#L184-L188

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

theorem Besicovitch.Example.summable_jumpHeight (n : ℕ) : Summable fun m : ℕ ↦ jumpHeight (n + 1 + m) := by sorry
