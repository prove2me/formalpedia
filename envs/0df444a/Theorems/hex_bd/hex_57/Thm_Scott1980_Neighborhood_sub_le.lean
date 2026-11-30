-- Prove2me | Theorems.hex_bd.hex_57.Thm_Scott1980_Neighborhood_sub_le
-- name    : Scott1980.Neighborhood.sub_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:37:30.835282+00:00
-- url     : https://prove2.me/theorems/bd573ae4-e43b-5423-ab0c-9ae9bbce824a
-- title:
--   Neighborhood: sub le
-- statement:
--   **`sub f ≤ f`, unconditionally (Scott 1981, PRG-19).** "`X ⊆ Y, f Y ⊆ Z` always implies
--   `X f Z`" — a bare narrow-input/widen-output monotonicity calculation, needing nothing about `f`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem86.lean#L124-L128
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem86.lean#L124-L128

import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_d3.hex_d2.Def_Scott1980_Neighborhood_Exercise213
import Definitions.hex_fa.hex_3f.Def_Scott1980_Neighborhood_Proposition611
import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.sub_le (f : ApproximableMap E E) : sub f ≤ f := by sorry
