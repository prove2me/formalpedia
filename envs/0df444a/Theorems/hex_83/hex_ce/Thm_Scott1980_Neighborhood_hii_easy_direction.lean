-- Prove2me | Theorems.hex_83.hex_ce.Thm_Scott1980_Neighborhood_hii_easy_direction
-- name    : Scott1980.Neighborhood.hii_easy_direction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:58:10.862234+00:00
-- url     : https://prove2.me/theorems/83ce067e-7756-5702-ad4a-f3281e877bb3
-- title:
--   Neighborhood: hii easy direction
-- statement:
--   **Exercise 8.27(b)(3), the `⟸` half — closes unconditionally, for any `d` at all.** Direct
--   specialization of `Theorem85.lean`'s newly-extracted `mem_of_exists_rel_self` (no hypothesis on
--   `a` needed) to `a := piD d`. The remaining, genuinely hard direction is documented above and in
--   `HANDOFF.md`; **not** attempted here.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L572-L576
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L572-L576

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.hii_easy_direction (d : ApproximableMap U U) (x : (funSpace U U).Element)
    {Y : Set (ApproximableMap U U)} (hYE : (funSpace U U).mem Y)
    {X : Set (ApproximableMap U U)} (hXx : x.mem X) (hXY : X ⊆ Y) (hXX : (piD d).rel X X) :
    ((piD d).toElementMap x).mem Y := by sorry
