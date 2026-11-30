-- Prove2me | Theorems.hex_74.hex_8d.Thm_Scott1980_Neighborhood_primrec_fixStp
-- name    : Scott1980.Neighborhood.primrec_fixStp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:12:49.171317+00:00
-- url     : https://prove2.me/theorems/748d1a86-6f4a-5a71-8272-9e60d022ff50
-- title:
--   Neighborhood: primrec fix Stp
-- statement:
--   The Neighborhood construction uses the primrec fix Stp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem76.lean#L224-L241
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem76.lean#L224-L241

import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_fe.hex_e8.Def_Scott1980_Neighborhood_Theorem76
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
variable (P : ComputablePresentation V)

theorem Scott1980.Neighborhood.primrec_fixStp (fincl : ℕ → ℕ) (hfinclp : Nat.Primrec fincl) :
    Nat.Primrec (fixStp fincl) := by sorry
