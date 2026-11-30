-- Prove2me | Theorems.hex_64.hex_22.Thm_Scott1980_Neighborhood_NeighborhoodSystem_interUpTo_pairSeq
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.interUpTo_pairSeq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:17:24.881014+00:00
-- url     : https://prove2.me/theorems/64225b1e-a9ad-5947-8650-7bd52489e357
-- title:
--   Neighborhood System: inter Up To pair Seq
-- statement:
--   The Neighborhood System construction uses the inter Up To pair Seq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise127.lean#L75-L78
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise127.lean#L75-L78

import Definitions.hex_64.hex_f6.Def_Scott1980_Neighborhood_Exercise118
import Mathlib.Tactic
import Definitions.hex_00.hex_03.Def_Scott1980_Neighborhood_Exercise127
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.interUpTo_pairSeq (U W : Set α) :
    V.interUpTo (pairSeq U W) 2 = V.master ∩ U ∩ W := by sorry
