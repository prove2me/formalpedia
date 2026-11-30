-- Prove2me | Theorems.hex_83.hex_eb.Thm_Scott1980_Neighborhood_Exercise221_memB_imp_memC
-- name    : Scott1980.Neighborhood.Exercise221.memB_imp_memC
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:30:14.782245+00:00
-- url     : https://prove2.me/theorems/83ebe201-c60d-5925-9ee4-585bb62daf84
-- title:
--   Exercise221: mem B imp mem C
-- statement:
--   **`𝔹 ⊆ 𝒞`.** Every neighbourhood of `𝔹` is a neighbourhood of `𝒞`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise221.lean#L139-L140
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise221.lean#L139-L140

import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_c6.hex_c6.Def_Scott1980_Neighborhood_Exercise221
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise221
open Scott1980.Neighborhood NeighborhoodSystem ExampleB

theorem Scott1980.Neighborhood.Exercise221.memB_imp_memC {X : Set Str} (hX : B.mem X) : C.mem X := by sorry
