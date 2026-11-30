-- Prove2me | Theorems.hex_70.hex_7f.Thm_P2M_Scott1980_Neighborhood_Exercise220_toSet_interMap__38e151cf41c2
-- name    : P2M_Scott1980_Neighborhood_Exercise220_toSet_interMap__38e151cf41c2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:29:51.898122+00:00
-- url     : https://prove2.me/theorems/707f2d34-8885-5fa2-b42b-c11e56adfb5b
-- title:
--   P2 M Scott1980 Neighborhood Exercise220 to Set inter Map  38e151cf41c2: P2 M Scott1980 Neighborhood Exercise220 to Set inter Map  38e151cf41c2
-- statement:
--   The P2 M Scott1980 Neighborhood Exercise220 to Set inter Map  38e151cf41c2 construction uses the P2 M Scott1980 Neighborhood Exercise220 to Set inter Map  38e151cf41c2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise220.lean#L277-L289
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise220.lean#L277-L289

import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Mathlib.Data.Set.Finite.Basic
import Definitions.hex_d1.hex_56.Def_Scott1980_Neighborhood_Exercise220
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise220
open Scott1980.Neighborhood NeighborhoodSystem

theorem P2M_Scott1980_Neighborhood_Exercise220_toSet_interMap__38e151cf41c2 (x y : powerSet.Element) :
    toSet (interMap₂.toElementMap₂ x y) = toSet x ∩ toSet y := by sorry

alias «Scott1980».«Neighborhood».«Exercise220».«toSet_interMap₂» := P2M_Scott1980_Neighborhood_Exercise220_toSet_interMap__38e151cf41c2
