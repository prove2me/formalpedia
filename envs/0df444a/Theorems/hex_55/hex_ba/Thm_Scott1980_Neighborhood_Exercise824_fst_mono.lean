-- Prove2me | Theorems.hex_55.hex_ba.Thm_Scott1980_Neighborhood_Exercise824_fst_mono
-- name    : Scott1980.Neighborhood.Exercise824.fst_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:02:30.839686+00:00
-- url     : https://prove2.me/theorems/55ba1102-3c82-51ad-be0e-942b0ce1a3ef
-- title:
--   Exercise824: fst mono
-- statement:
--   The Exercise824 construction uses the fst mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise824.lean#L144-L147
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise824.lean#L144-L147

import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Definitions.hex_94.hex_3a.Def_Scott1980_Neighborhood_Exercise824
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6 Exercise823
open Scott1980.Neighborhood.Exercise824
variable {α : Type} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.Exercise824.fst_mono {z z' : (PairSpace (E := E)).Element} (h : z ≤ z') : z.fst ≤ z'.fst := by sorry
