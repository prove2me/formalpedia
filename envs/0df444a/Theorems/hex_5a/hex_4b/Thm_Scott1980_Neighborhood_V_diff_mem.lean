-- Prove2me | Theorems.hex_5a.hex_4b.Thm_Scott1980_Neighborhood_V_diff_mem
-- name    : Scott1980.Neighborhood.V_diff_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:14:30.774133+00:00
-- url     : https://prove2.me/theorems/5a4b4de0-6594-53a7-a3be-8d6c5826c678
-- title:
--   Neighborhood: V diff mem
-- statement:
--   **`V` is closed under set-difference of two of its own neighbourhoods** (or the difference is
--   empty).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812c.lean#L122-L127
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812c.lean#L122-L127

import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Definitions.hex_30.hex_7a.Def_Scott1980_Neighborhood_Exercise812c
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem

theorem Scott1980.Neighborhood.V_diff_mem {X Y : Set ℕ} (hX : V.mem X) (hY : V.mem Y) : X \ Y = ∅ ∨ V.mem (X \ Y) := by sorry
