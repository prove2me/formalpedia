-- Prove2me | Theorems.hex_d5.hex_22.Thm_Scott1980_Neighborhood_myFoldCode_eq
-- name    : Scott1980.Neighborhood.myFoldCode_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:00:05.699931+00:00
-- url     : https://prove2.me/theorems/d5223d87-42c3-5172-aa8b-00158caeb764
-- title:
--   Neighborhood: my Fold Code eq
-- statement:
--   The Neighborhood construction uses the my Fold Code eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88i.lean#L149-L156
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88i.lean#L149-L156

import Definitions.hex_82.hex_45.Def_Scott1980_Neighborhood_Theorem88h
import Definitions.hex_56.hex_14.Def_Scott1980_Neighborhood_Theorem88i
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α} (P : ComputablePresentation V)
  (qChar cons : ℕ → ℕ)
variable {P qChar cons}
variable (P qChar cons)

theorem Scott1980.Neighborhood.myFoldCode_eq (c : ℕ) : myFoldCode P qChar cons c = myFold P qChar cons (decodeList c) := by sorry
