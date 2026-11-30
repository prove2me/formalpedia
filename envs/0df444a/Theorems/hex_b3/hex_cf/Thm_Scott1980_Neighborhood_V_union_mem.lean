-- Prove2me | Theorems.hex_b3.hex_cf.Thm_Scott1980_Neighborhood_V_union_mem
-- name    : Scott1980.Neighborhood.V_union_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:33:04.860764+00:00
-- url     : https://prove2.me/theorems/b3cfe4c1-9ff7-56c2-8c90-fa2fae742114
-- title:
--   Neighborhood: V union mem
-- statement:
--   **`V` is closed under binary union**, as long as the result is non-empty — mirrors
--   `Definition87.lean`'s `U_union_mem`, needed to reassemble Scott's literal finite unions.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812.lean#L288-L300
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812.lean#L288-L300

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.Combinatorics.Colex
import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem

theorem Scott1980.Neighborhood.V_union_mem {X Y : Set ℕ} (hX : X = ∅ ∨ V.mem X) (hY : Y = ∅ ∨ V.mem Y) :
    X ∪ Y = ∅ ∨ V.mem (X ∪ Y) := by sorry
