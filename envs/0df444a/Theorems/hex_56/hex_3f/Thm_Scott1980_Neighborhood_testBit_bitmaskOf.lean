-- Prove2me | Theorems.hex_56.hex_3f.Thm_Scott1980_Neighborhood_testBit_bitmaskOf
-- name    : Scott1980.Neighborhood.testBit_bitmaskOf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:33:38.246628+00:00
-- url     : https://prove2.me/theorems/563f04f5-0279-4011-8a83-52cda4be0fff
-- title:
--   Neighborhood: test Bit bitmask Of
-- statement:
--   The Neighborhood construction uses the test Bit bitmask Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise813a.lean#L76-L77
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise813a.lean#L76-L77

import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Definitions.hex_24.hex_ef.Def_Scott1980_Neighborhood_Exercise812g4
import Definitions.hex_3e.hex_30.Def_Scott1980_Neighborhood_Exercise813a
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem

theorem Scott1980.Neighborhood.testBit_bitmaskOf {s : Finset ℕ} {i : ℕ} : (bitmaskOf s).testBit i ↔ i ∈ s := by sorry
