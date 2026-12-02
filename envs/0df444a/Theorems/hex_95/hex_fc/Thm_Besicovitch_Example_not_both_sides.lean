-- Prove2me | Theorems.hex_95.hex_fc.Thm_Besicovitch_Example_not_both_sides
-- name    : Besicovitch.Example.not_both_sides
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:03:18.852467+00:00
-- url     : https://prove2.me/theorems/95fc6bbe-770e-5c29-89e2-40640ec3d23e
-- title:
--   Example: not both sides
-- statement:
--   **Key lemma.** A set on which `g` is `L`-Lipschitz meets at most one side of a grid point.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Avoid.lean#L69-L96
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Avoid.lean#L69-L96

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

theorem Besicovitch.Example.not_both_sides {L : ℝ≥0} {A : Set ℝ} (hg : LipschitzOnWith L besicovitchFun A)
    {n : ℕ} (hn : 1 ≤ n) (i : ℤ) {x y : ℝ} (hx : x ∈ A) (hy : y ∈ A)
    (hx' : x ∈ Ioo (gridPoint n i - margin L n) (gridPoint n i))
    (hy' : y ∈ Ico (gridPoint n i) (gridPoint n i + margin L n)) : False := by sorry
