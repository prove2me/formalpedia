-- Prove2me | Theorems.hex_92.hex_99.Thm_Scott1980_Neighborhood_Example43_N_bot_mem
-- name    : Scott1980.Neighborhood.Example43.N_bot_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:54:56.851466+00:00
-- url     : https://prove2.me/theorems/9299617b-c351-55e4-b7c2-435d85f9ccc1
-- title:
--   Example43: N bot mem
-- statement:
--   `⊥ ∈ N` reads: a neighbourhood lies in `⊥` iff it is the whole space `ℕ`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example43.lean#L99-L99
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example43.lean#L99-L99

import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example43
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.Example43.N_bot_mem {X : Set ℕ} : N.bot.mem X ↔ X = Set.univ := by sorry
