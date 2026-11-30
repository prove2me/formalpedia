-- Prove2me | Theorems.hex_6f.hex_68.Thm_Scott1980_Neighborhood_mem_interList
-- name    : Scott1980.Neighborhood.mem_interList
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:08:46.684289+00:00
-- url     : https://prove2.me/theorems/6f68db10-1c08-5bda-8995-a23558aeb4b7
-- title:
--   Neighborhood: mem inter List
-- statement:
--   The Neighborhood construction uses the mem inter List property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L58-L69
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L58-L69

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.mem_interList {base : Set β} {M : List (Set β)} {z : β} :
    z ∈ interList base M ↔ z ∈ base ∧ ∀ Y ∈ M, z ∈ Y := by sorry
