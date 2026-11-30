-- Prove2me | Theorems.hex_d3.hex_9a.Thm_Scott1980_Neighborhood_V_mem_nonempty
-- name    : Scott1980.Neighborhood.V_mem_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:16:17.979229+00:00
-- url     : https://prove2.me/theorems/d39a1f8e-29b3-4b0c-89e6-3988e86513b9
-- title:
--   Neighborhood: V mem nonempty
-- statement:
--   The Neighborhood construction uses the V mem nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812c.lean#L163-L164
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812c.lean#L163-L164

import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Definitions.hex_30.hex_7a.Def_Scott1980_Neighborhood_Exercise812c
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem

theorem Scott1980.Neighborhood.V_mem_nonempty {X : Set ℕ} (hX : V.mem X) : X.Nonempty := by sorry
