-- Prove2me | Theorems.hex_82.hex_40.Thm_Scott1980_Neighborhood_primrec_atomUPos
-- name    : Scott1980.Neighborhood.primrec_atomUPos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:04:55.690135+00:00
-- url     : https://prove2.me/theorems/82403f3c-ab78-5a38-85ad-2bb05d111dcb
-- title:
--   Neighborhood: primrec atom UPos
-- statement:
--   The Neighborhood construction uses the primrec atom UPos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L315-L317
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L315-L317

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.primrec_atomUPos : Nat.Primrec (fun t : ℕ => atomUPos P t.unpair.1 t.unpair.2) := by sorry
