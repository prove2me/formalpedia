-- Prove2me | Theorems.hex_a5.hex_8d.Thm_Scott1980_Neighborhood_Exercise215_not_isOpen_singleton_botElt
-- name    : Scott1980.Neighborhood.Exercise215.not_isOpen_singleton_botElt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:26:23.87493+00:00
-- url     : https://prove2.me/theorems/a58d3b53-0f0f-55da-8c51-8dd456ef4ec7
-- title:
--   Exercise215: not is Open singleton bot Elt
-- statement:
--   **The opens of `|𝒪|`.** `{⊥}` is not open: `⊥` is the generic point. (The basic neighbourhood of
--   `⊥` is `[Δ] = |𝒪|`, which is not contained in `{⊥}` because it also contains `⊤`.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise215.lean#L150-L157
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise215.lean#L150-L157

import Definitions.hex_d3.hex_d2.Def_Scott1980_Neighborhood_Exercise213
import Definitions.hex_aa.hex_a0.Def_Scott1980_Neighborhood_Exercise215
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise215
open Scott1980.Neighborhood NeighborhoodSystem

theorem Scott1980.Neighborhood.Exercise215.not_isOpen_singleton_botElt : ¬ IsOpen ({botElt} : Set O.Element) := by sorry
