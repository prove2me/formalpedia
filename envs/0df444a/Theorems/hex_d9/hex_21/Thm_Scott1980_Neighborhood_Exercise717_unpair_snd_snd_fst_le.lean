-- Prove2me | Theorems.hex_d9.hex_21.Thm_Scott1980_Neighborhood_Exercise717_unpair_snd_snd_fst_le
-- name    : Scott1980.Neighborhood.Exercise717.unpair_snd_snd_fst_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:25:26.257265+00:00
-- url     : https://prove2.me/theorems/d921f34f-f125-5733-b629-63f3fe263a61
-- title:
--   Exercise717: unpair snd snd fst le
-- statement:
--   A decoded sub-component is `≤` the code it is decoded from.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise717Part2.lean#L299-L303
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise717Part2.lean#L299-L303

import Definitions.hex_8b.hex_48.Def_Scott1980_Neighborhood_Exercise717
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_6d.hex_ed.Def_Scott1980_Neighborhood_Proposition77
import Definitions.hex_37.hex_2c.Def_Scott1980_Neighborhood_Exercise717Part2
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap Example61 Exercise510 Proposition77
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
open Scott1980.Neighborhood.Exercise717
variable {u : ApproximableMap D E} {v : ApproximableMap (prod E E) E}

theorem Scott1980.Neighborhood.Exercise717.unpair_snd_snd_fst_le (c : ℕ) : c.unpair.2.unpair.2.unpair.1 ≤ c := by sorry
