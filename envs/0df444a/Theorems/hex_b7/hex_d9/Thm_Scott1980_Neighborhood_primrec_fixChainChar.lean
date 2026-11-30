-- Prove2me | Theorems.hex_b7.hex_d9.Thm_Scott1980_Neighborhood_primrec_fixChainChar
-- name    : Scott1980.Neighborhood.primrec_fixChainChar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:12:55.248174+00:00
-- url     : https://prove2.me/theorems/b7d91e73-300c-53a3-a9f0-049850967b96
-- title:
--   Neighborhood: primrec fix Chain Char
-- statement:
--   The Neighborhood construction uses the primrec fix Chain Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem76.lean#L257-L260
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem76.lean#L257-L260

import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_fe.hex_e8.Def_Scott1980_Neighborhood_Theorem76
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
variable (P : ComputablePresentation V)

theorem Scott1980.Neighborhood.primrec_fixChainChar (fincl : ℕ → ℕ) (hfinclp : Nat.Primrec fincl) :
    Nat.Primrec (fun t => fixChainChar P fincl t.unpair.1 t.unpair.2) := by sorry
