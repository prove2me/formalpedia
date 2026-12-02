-- Prove2me | Theorems.hex_c4.hex_ec.Thm_Besicovitch_Example_ordConnected_avoid_inter_cell
-- name    : Besicovitch.Example.ordConnected_avoid_inter_cell
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:03:53.680857+00:00
-- url     : https://prove2.me/theorems/c4eca6a8-8222-5553-9550-59d29324d0cd
-- title:
--   Example: ord Connected avoid inter cell
-- statement:
--   The avoided set meets every coarser cell in an order-connected set.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Avoid.lean#L119-L138
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Avoid.lean#L119-L138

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

theorem Besicovitch.Example.ordConnected_avoid_inter_cell (L : ℝ) {n m : ℕ} (hnm : n ≤ m) (j : ℤ) :
    (avoid L n ∩ cell m j).OrdConnected := by sorry
