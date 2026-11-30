-- Prove2me | Theorems.hex_8f.hex_6e.Thm_Scott1980_Neighborhood_PFmap_comp
-- name    : Scott1980.Neighborhood.PFmap_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:25:38.434016+00:00
-- url     : https://prove2.me/theorems/8f6e5379-113d-59c5-87c1-628b3b0fa240
-- title:
--   Neighborhood: PFmap comp
-- statement:
--   **Exercise 7.19 — `ℙ` preserves composition.** `ℙ(g ∘ f) = ℙg ∘ ℙf`. The forward direction
--   constructs the intermediate `ℙE`-neighbourhood from `comp_witness`; the backward direction merely
--   threads the existential witnesses.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise719.lean#L227-L257
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise719.lean#L227-L257

import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_8e.hex_2f.Def_Scott1980_Neighborhood_Exercise719
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*}
variable {V : NeighborhoodSystem α} {W : NeighborhoodSystem β} {U : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.PFmap_comp (g : ApproximableMap W U) (f : ApproximableMap V W) :
    PFmap (g.comp f) = (PFmap g).comp (PFmap f) := by sorry
