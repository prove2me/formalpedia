-- Prove2me | Theorems.hex_cb.hex_f4.Thm_Scott1980_Neighborhood_mem_generator
-- name    : Scott1980.Neighborhood.mem_generator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:33:02.515546+00:00
-- url     : https://prove2.me/theorems/cbf4dd9c-89ca-5bb4-969a-ec1117c51360
-- title:
--   Neighborhood: mem generator
-- statement:
--   The Neighborhood construction uses the mem generator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise813a.lean#L85-L85
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise813a.lean#L85-L85

import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Definitions.hex_24.hex_ef.Def_Scott1980_Neighborhood_Exercise812g4
import Definitions.hex_3e.hex_30.Def_Scott1980_Neighborhood_Exercise813a
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem

theorem Scott1980.Neighborhood.mem_generator {i n : ℕ} : n ∈ generator i ↔ n.testBit i = true := by sorry
