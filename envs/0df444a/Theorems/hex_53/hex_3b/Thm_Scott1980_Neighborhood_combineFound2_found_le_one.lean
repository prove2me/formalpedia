-- Prove2me | Theorems.hex_53.hex_3b.Thm_Scott1980_Neighborhood_combineFound2_found_le_one
-- name    : Scott1980.Neighborhood.combineFound2_found_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:18:03.029307+00:00
-- url     : https://prove2.me/theorems/533bc1ff-c1ff-4aed-8146-7ba5abd3b5c3
-- title:
--   Neighborhood: combine Found2 found le one
-- statement:
--   The Neighborhood construction uses the combine Found2 found le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812d.lean#L2916-L2926
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812d.lean#L2916-L2926

import Definitions.hex_30.hex_7a.Def_Scott1980_Neighborhood_Exercise812c
import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_df.hex_1d.Def_Scott1980_Neighborhood_Exercise718
import Definitions.hex_0f.hex_17.Def_Scott1980_Neighborhood_Exercise812d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap Exercise718

theorem Scott1980.Neighborhood.combineFound2_found_le_one {γ : Type*} {W : NeighborhoodSystem γ}
    {Q : ComputablePresentation W} (hUnion : IsComputableUnion Q) {r0 r1 : ℕ}
    (h0 : r0.unpair.1 ≤ 1) (h1 : r1.unpair.1 ≤ 1) :
    (combineFound2 hUnion r0 r1).unpair.1 ≤ 1 := by sorry
