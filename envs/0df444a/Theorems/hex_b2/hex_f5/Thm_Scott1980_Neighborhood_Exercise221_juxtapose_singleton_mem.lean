-- Prove2me | Theorems.hex_b2.hex_f5.Thm_Scott1980_Neighborhood_Exercise221_juxtapose_singleton_mem
-- name    : Scott1980.Neighborhood.Exercise221.juxtapose_singleton_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:34:44.565414+00:00
-- url     : https://prove2.me/theorems/b2f54dd5-d237-5458-8dbc-2adabcab7ee3
-- title:
--   Exercise221: juxtapose singleton mem
-- statement:
--   **`σy` for a total finite `x = ↑{σ}`.** When the first argument is the total finite sequence
--   `σ`, juxtaposition prepends `σ` to `y`: `Z ∈ (↑{σ})y` iff `Z` contains `σY'` for some `Y' ∈ y`. The
--   coarser cone witnesses `σΣ* ∈ ↑{σ}` add nothing, since `σΔ = σΣ*` is itself of the form `σY'`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise221.lean#L279-L296
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise221.lean#L279-L296

import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_c6.hex_c6.Def_Scott1980_Neighborhood_Exercise221
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise221
open Scott1980.Neighborhood NeighborhoodSystem ExampleB

theorem Scott1980.Neighborhood.Exercise221.juxtapose_singleton_mem (σ : Str) (y : C.Element) {Z : Set Str} :
    (juxtapose.toElementMap₂ (singletonElt σ) y).mem Z ↔
      C.mem Z ∧ ∃ Y', y.mem Y' ∧ prepend σ Y' ⊆ Z := by sorry
