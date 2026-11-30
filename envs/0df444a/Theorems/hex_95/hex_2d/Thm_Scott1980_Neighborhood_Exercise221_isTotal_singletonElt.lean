-- Prove2me | Theorems.hex_95.hex_2d.Thm_Scott1980_Neighborhood_Exercise221_isTotal_singletonElt
-- name    : Scott1980.Neighborhood.Exercise221.isTotal_singletonElt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:32:52.94391+00:00
-- url     : https://prove2.me/theorems/952de09a-75de-5c94-be5c-b5c42d469aa7
-- title:
--   Exercise221: is Total singleton Elt
-- statement:
--   **Total finite sequences.** `↑{σ}` is a total (maximal) element of `|𝒞|`: any element above it
--   must equal it, because `{σ}` is a minimal nonempty neighbourhood. This is what was *false* in `𝔹`,
--   where finite sequences gave only the partial `σ⊥`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise221.lean#L167-L174
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise221.lean#L167-L174

import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_c6.hex_c6.Def_Scott1980_Neighborhood_Exercise221
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise221
open Scott1980.Neighborhood NeighborhoodSystem ExampleB

theorem Scott1980.Neighborhood.Exercise221.isTotal_singletonElt (σ : Str) : C.IsTotal (singletonElt σ) := by sorry
