-- Prove2me | Theorems.hex_89.hex_24.Thm_Scott1980_Neighborhood_Exercise722_mulElem_bot_le
-- name    : Scott1980.Neighborhood.Exercise722.mulElem_bot_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:46:52.796707+00:00
-- url     : https://prove2.me/theorems/8924627c-3e63-5127-bcc7-69d674449c3a
-- title:
--   Exercise722: mul Elem bot le
-- statement:
--   **`⊥` is a left-annihilator up to `≤`**: `⊥·y ≤ y`. (`⊥`'s only neighbourhood is `Δ = Σ`, and
--   `Y ⊆ Σ·Y` via the empty-word split, so any witness collapses onto `y` itself.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722.lean#L345-L350
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722.lean#L345-L350

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Mathlib.Data.Set.Insert
import Definitions.hex_b3.hex_ca.Def_Scott1980_Neighborhood_Exercise722
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.Exercise722.mulElem_bot_le (y : Ssys.Element) : mulElem Ssys.bot y ≤ y := by sorry
