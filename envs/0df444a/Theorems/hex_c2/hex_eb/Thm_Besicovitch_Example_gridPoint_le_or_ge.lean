-- Prove2me | Theorems.hex_c2.hex_eb.Thm_Besicovitch_Example_gridPoint_le_or_ge
-- name    : Besicovitch.Example.gridPoint_le_or_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:03:23.978309+00:00
-- url     : https://prove2.me/theorems/c2eb789b-6211-5bca-b89d-83e0cff1fd49
-- title:
--   Example: grid Point le or ge
-- statement:
--   A level-`m` grid point is not strictly inside a level-`m` cell.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Avoid.lean#L110-L116
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Avoid.lean#L110-L116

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

theorem Besicovitch.Example.gridPoint_le_or_ge (m : ℕ) (k j : ℤ) :
    gridPoint m k ≤ j * cellLength m ∨ (j + 1) * cellLength m ≤ gridPoint m k := by sorry
