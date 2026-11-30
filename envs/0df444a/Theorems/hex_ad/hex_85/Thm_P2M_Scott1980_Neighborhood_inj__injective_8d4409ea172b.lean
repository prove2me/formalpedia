-- Prove2me | Theorems.hex_ad.hex_85.Thm_P2M_Scott1980_Neighborhood_inj__injective_8d4409ea172b
-- name    : P2M_Scott1980_Neighborhood_inj__injective_8d4409ea172b
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:47:03.104411+00:00
-- url     : https://prove2.me/theorems/ad858ec1-c172-5ad8-a337-cda3c8852ffa
-- title:
--   P2 M Scott1980 Neighborhood inj  injective 8d4409ea172b: P2 M Scott1980 Neighborhood inj  injective 8d4409ea172b
-- statement:
--   The P2 M Scott1980 Neighborhood inj  injective 8d4409ea172b construction uses the P2 M Scott1980 Neighborhood inj  injective 8d4409ea172b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise318.lean#L118-L119
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise318.lean#L118-L119

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Insert
import Definitions.hex_e4.hex_4d.Def_Scott1980_Neighborhood_Exercise318
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*}

theorem P2M_Scott1980_Neighborhood_inj__injective_8d4409ea172b {X X' : Set α} (h : (inj₀ X : Set (Option (α ⊕ β))) = inj₀ X') : X = X' := by sorry

alias «Scott1980».«Neighborhood».«inj₀_injective» := P2M_Scott1980_Neighborhood_inj__injective_8d4409ea172b
