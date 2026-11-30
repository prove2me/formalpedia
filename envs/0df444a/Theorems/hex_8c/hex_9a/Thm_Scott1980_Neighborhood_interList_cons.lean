-- Prove2me | Theorems.hex_8c.hex_9a.Thm_Scott1980_Neighborhood_interList_cons
-- name    : Scott1980.Neighborhood.interList_cons
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:09:19.422526+00:00
-- url     : https://prove2.me/theorems/8c9a2d4e-7205-557e-9c3b-85eb6dbd547b
-- title:
--   Neighborhood: inter List cons
-- statement:
--   The Neighborhood construction uses the inter List cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L55-L56
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L55-L56

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.interList_cons (base : Set β) (Y : Set β) (M : List (Set β)) :
    interList base (Y :: M) = Y ∩ interList base M := by sorry
