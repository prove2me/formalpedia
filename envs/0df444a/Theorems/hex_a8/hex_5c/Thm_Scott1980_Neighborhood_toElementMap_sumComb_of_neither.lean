-- Prove2me | Theorems.hex_a8.hex_5c.Thm_Scott1980_Neighborhood_toElementMap_sumComb_of_neither
-- name    : Scott1980.Neighborhood.toElementMap_sumComb_of_neither
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:30:35.186348+00:00
-- url     : https://prove2.me/theorems/a85c400c-b3fe-56c6-b68f-f52086962616
-- title:
--   Neighborhood: to Element Map sum Comb of neither
-- statement:
--   **On a point reaching neither copy** (in particular, `𝒰`'s own `⊥`, via `jPlus_bot_eq_bot`),
--   `sumComb a b` sends it to `𝒰`'s `⊥`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810.lean#L335-L357
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition810.lean#L335-L357

import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.toElementMap_sumComb_of_neither {a b : ApproximableMap U U} {x : U.Element}
    (hN : ∀ W, (jPlus.toElementMap x).mem W → W = (sum U U U_mem_nonempty U_mem_nonempty).master) :
    (sumComb a b).toElementMap x = U.bot := by sorry
