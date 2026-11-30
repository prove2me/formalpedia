-- Prove2me | Theorems.hex_64.hex_f5.Thm_Scott1980_Neighborhood_rel_interList_of_selection
-- name    : Scott1980.Neighborhood.rel_interList_of_selection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:11:02.994715+00:00
-- url     : https://prove2.me/theorems/64f56cc2-fc21-533d-9dbe-750c06875be0
-- title:
--   Neighborhood: rel inter List of selection
-- statement:
--   A witness map `f ∈ stepFun L` relates a common lower neighbourhood `Z` of the *selected* inputs
--   to the intersection of the *selected* outputs. The selection `sub` is processed entry-by-entry with
--   `inter_right`, so the proof is choice-free (no inclusion case-split).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L79-L95
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L79-L95

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.rel_interList_of_selection {f : ApproximableMap V₀ V₁}
    {Z : Set α} (hZ : V₀.mem Z) {sub : List (Set α × Set β)}
    (hmem : ∀ p ∈ sub, f.rel p.1 p.2) (hZle : ∀ p ∈ sub, Z ⊆ p.1) :
    f.rel Z (interList V₁.master (sub.map Prod.snd)) := by sorry
