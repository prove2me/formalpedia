-- Prove2me | Theorems.hex_55.hex_7e.Thm_Scott1980_Neighborhood_U_union_mem
-- name    : Scott1980.Neighborhood.U_union_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:40.401892+00:00
-- url     : https://prove2.me/theorems/557eeb4c-e1d3-5fc0-acec-76523576d030
-- title:
--   Neighborhood: U union mem
-- statement:
--   **`U` is closed under binary union**, as long as the result is non-empty: if `X` and `Y` are
--   each either empty or `U`-neighbourhoods, so is `X ∪ Y`. Unlike intersection (Definition 8.7's
--   `inter_mem`), this needs no consistency witness — `U`'s neighbourhoods are *by definition* finite
--   unions of intervals, so unioning two presenting lists (`++`) always presents the union.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition87.lean#L272-L283
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition87.lean#L272-L283

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Lattice
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Order.CompleteLattice.Finset
import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem

theorem Scott1980.Neighborhood.U_union_mem {X Y : Set ℚ} (hX : X = ∅ ∨ U.mem X) (hY : Y = ∅ ∨ U.mem Y) :
    X ∪ Y = ∅ ∨ U.mem (X ∪ Y) := by sorry
