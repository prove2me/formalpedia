-- Prove2me | Theorems.hex_88.hex_f9.Thm_Scott1980_Neighborhood_Example43_constLiftN_bot
-- name    : Scott1980.Neighborhood.Example43.constLiftN_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:53:38.999244+00:00
-- url     : https://prove2.me/theorems/88f9e8c1-1fec-5347-b8ba-9d090c57d5c2
-- title:
--   Example43: const Lift N bot
-- statement:
--   **Computation on bottom (strictness).** `f(⊥) = ⊥`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example43.lean#L188-L202
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example43.lean#L188-L202

import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example43
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.Example43.constLiftN_bot {β : Type*} (V : NeighborhoodSystem β) (val : ℕ → V.Element) :
    (constLiftN V val).toElementMap N.bot = V.bot := by sorry
