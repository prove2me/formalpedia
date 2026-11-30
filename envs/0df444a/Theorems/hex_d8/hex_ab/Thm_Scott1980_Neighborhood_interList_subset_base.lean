-- Prove2me | Theorems.hex_d8.hex_ab.Thm_Scott1980_Neighborhood_interList_subset_base
-- name    : Scott1980.Neighborhood.interList_subset_base
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:18:58.351517+00:00
-- url     : https://prove2.me/theorems/d8ab7202-b004-47c8-b885-a5b5c7970f61
-- title:
--   Neighborhood: inter List subset base
-- statement:
--   The Neighborhood construction uses the inter List subset base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L71-L72
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L71-L72

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.interList_subset_base {base : Set β} {M : List (Set β)} : interList base M ⊆ base := by sorry
