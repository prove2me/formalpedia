-- Prove2me | Theorems.hex_c0.hex_5f.Thm_Scott1980_Neighborhood_Example23_eq_botElt_of_le
-- name    : Scott1980.Neighborhood.Example23.eq_botElt_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:07:03.718578+00:00
-- url     : https://prove2.me/theorems/c05f562f-7d11-533b-9e71-7ae65050a674
-- title:
--   Example23: eq bot Elt of le
-- statement:
--   **`⊥` is the unique common lower bound of `true` and `false`.** Any `a : |𝒯|` approximated by
--   *both* total elements is `⊥` — `𝒯`'s flatness. (Exercise 2.16's uniqueness argument: reading no
--   tokens yet is the only state consistent with committing to either verdict.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example23.lean#L73-L74
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example23.lean#L73-L74

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_ee.hex_59.Def_Scott1980_Neighborhood_Example12
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example23
open Scott1980.Neighborhood NeighborhoodSystem ExampleB

theorem Scott1980.Neighborhood.Example23.eq_botElt_of_le {a : T.Element} (h0 : a ≤ trueElt) (h1 : a ≤ falseElt) : a = botElt := by sorry
