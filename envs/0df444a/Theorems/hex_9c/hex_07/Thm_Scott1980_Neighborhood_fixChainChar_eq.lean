-- Prove2me | Theorems.hex_9c.hex_07.Thm_Scott1980_Neighborhood_fixChainChar_eq
-- name    : Scott1980.Neighborhood.fixChainChar_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:12:49.522328+00:00
-- url     : https://prove2.me/theorems/9c07fc0d-346b-5383-82fa-5df7df9aa2f7
-- title:
--   Neighborhood: fix Chain Char eq
-- statement:
--   The Neighborhood construction uses the fix Chain Char eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem76.lean#L248-L255
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem76.lean#L248-L255

import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_fe.hex_e8.Def_Scott1980_Neighborhood_Theorem76
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
variable (P : ComputablePresentation V)

theorem Scott1980.Neighborhood.fixChainChar_eq (fincl : ℕ → ℕ) (c i : ℕ) :
    fixChainChar P fincl c i
      = List.foldl (fixPStep fincl c) (Nat.pair P.masterIdx 1) (decodeList i) := by sorry
