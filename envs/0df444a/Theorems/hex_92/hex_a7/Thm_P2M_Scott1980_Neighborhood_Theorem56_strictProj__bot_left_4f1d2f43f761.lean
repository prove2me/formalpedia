-- Prove2me | Theorems.hex_92.hex_a7.Thm_P2M_Scott1980_Neighborhood_Theorem56_strictProj__bot_left_4f1d2f43f761
-- name    : P2M_Scott1980_Neighborhood_Theorem56_strictProj__bot_left_4f1d2f43f761
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:55:43.259567+00:00
-- url     : https://prove2.me/theorems/92a77277-f885-5faf-8a03-44c5695fdc7d
-- title:
--   P2 M Scott1980 Neighborhood Theorem56 strict Proj  bot left 4f1d2f43f761: P2 M Scott1980 Neighborhood Theorem56 strict Proj  bot left 4f1d2f43f761
-- statement:
--   Strict in the first argument: `proj₀(⊥, m̂) = ⊥` (the output *is* `x₀ = ⊥`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem56.lean#L109-L114
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem56.lean#L109-L114

import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_86.hex_da.Def_Scott1980_Neighborhood_Theorem56
import Theorems.hex_05.hex_b6.Thm_Scott1980_Neighborhood_Example43_constLiftN_natElem
import Theorems.hex_b8.hex_2d.Thm_Scott1980_Neighborhood_Example43_predMap_bot
import Theorems.hex_cf.hex_38.Thm_Scott1980_Neighborhood_Example43_predMap_natElem_succ
import Theorems.hex_98.hex_0a.Thm_Scott1980_Neighborhood_Example43_predMap_natElem_zero
import Theorems.hex_ca.hex_85.Thm_Scott1980_Neighborhood_Example43_succMap_bot
import Theorems.hex_0e.hex_7e.Thm_Scott1980_Neighborhood_Example43_succMap_natElem
import Theorems.hex_ec.hex_79.Thm_Scott1980_Neighborhood_Example43_zeroMap_bot
import Theorems.hex_60.hex_4b.Thm_Scott1980_Neighborhood_Example43_zeroMap_natElem_succ
import Theorems.hex_9c.hex_6c.Thm_Scott1980_Neighborhood_Example43_zeroMap_natElem_zero

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Theorem56
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
open Scott1980.Neighborhood.Example43 (N natElem zeroElt succMap predMap zeroMap
  succMap_natElem succMap_bot predMap_natElem_succ predMap_natElem_zero predMap_bot
  zeroMap_natElem_zero zeroMap_natElem_succ zeroMap_bot constLiftN constLiftN_natElem)
open Scott1980.Neighborhood.Exercise326 (cond)

theorem P2M_Scott1980_Neighborhood_Theorem56_strictProj__bot_left_4f1d2f43f761 (m : ℕ) :
    strictProj₀.toElementMap (pair N.bot (natElem m)) = N.bot := by sorry

alias «Scott1980».«Neighborhood».«Theorem56».«strictProj₀_bot_left» := P2M_Scott1980_Neighborhood_Theorem56_strictProj__bot_left_4f1d2f43f761
