-- Prove2me | Theorems.hex_52.hex_3c.Thm_Scott1980_Neighborhood_Exercise722_denote_iff_evalFin
-- name    : Scott1980.Neighborhood.Exercise722.denote_iff_evalFin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:44:01.659972+00:00
-- url     : https://prove2.me/theorems/523c54f4-68e0-506a-86ac-247a7f1393ad
-- title:
--   Exercise722: denote iff eval Fin
-- statement:
--   **`denote e` via the `Finset` simulation.** `w` matches `e` iff some live state after reading
--   `w` is accepting — a decidable `Finset` intersection test.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Equiv.lean#L249-L262
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Equiv.lean#L249-L262

import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_ae.hex_f5.Def_Scott1980_Neighborhood_Exercise722Equiv
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability
open Sum Set

theorem Scott1980.Neighborhood.Exercise722.denote_iff_evalFin (e : SExpr) (w : List Bool) :
    w ∈ denote e ↔ (evalFin e w ∩ acceptFin e).Nonempty := by sorry
