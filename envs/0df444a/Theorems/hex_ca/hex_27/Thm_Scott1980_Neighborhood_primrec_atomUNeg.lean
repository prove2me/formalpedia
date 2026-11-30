-- Prove2me | Theorems.hex_ca.hex_27.Thm_Scott1980_Neighborhood_primrec_atomUNeg
-- name    : Scott1980.Neighborhood.primrec_atomUNeg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:05:04.338132+00:00
-- url     : https://prove2.me/theorems/ca27aa34-9bfc-5306-836e-38cde30bda05
-- title:
--   Neighborhood: primrec atom UNeg
-- statement:
--   The Neighborhood construction uses the primrec atom UNeg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L319-L321
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L319-L321

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.primrec_atomUNeg : Nat.Primrec (fun t : ℕ => atomUNeg P t.unpair.1 t.unpair.2) := by sorry
