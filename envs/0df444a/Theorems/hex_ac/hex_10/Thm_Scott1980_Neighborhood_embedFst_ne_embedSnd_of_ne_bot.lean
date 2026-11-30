-- Prove2me | Theorems.hex_ac.hex_10.Thm_Scott1980_Neighborhood_embedFst_ne_embedSnd_of_ne_bot
-- name    : Scott1980.Neighborhood.embedFst_ne_embedSnd_of_ne_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:08:12.303932+00:00
-- url     : https://prove2.me/theorems/ac101548-0754-5457-90b7-df64557484d2
-- title:
--   Neighborhood: embed Fst ne embed Snd of ne bot
-- statement:
--   **Multiplicity, product case.** `embedFst`/`embedSnd` (hence the two projection pairs above)
--   are genuinely *different maps* as soon as `D` has an element `x ≠ ⊥`: evaluating both at `x` gives
--   `⟨x, ⊥⟩` vs. `⟨⊥, x⟩`, which differ in their first coordinate (`fst_pair`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise820.lean#L140-L145
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise820.lean#L140-L145

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_6f.hex_07.Def_Scott1980_Neighborhood_Exercise820
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u v

theorem Scott1980.Neighborhood.embedFst_ne_embedSnd_of_ne_bot {α : Type u} {D : NeighborhoodSystem α} {x : D.Element}
    (hx : x ≠ D.bot) : embedFst D D ≠ embedSnd D D := by sorry
