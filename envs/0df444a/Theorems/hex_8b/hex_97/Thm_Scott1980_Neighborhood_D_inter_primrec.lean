-- Prove2me | Theorems.hex_8b.hex_97.Thm_Scott1980_Neighborhood_D_inter_primrec
-- name    : Scott1980.Neighborhood.D_inter_primrec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:14:12.889138+00:00
-- url     : https://prove2.me/theorems/8b97e36e-a2c6-5a0e-9997-90e63b1d21d7
-- title:
--   Neighborhood: D inter primrec
-- statement:
--   The Neighborhood construction uses the D inter primrec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88l.lean#L172-L173
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88l.lean#L172-L173

import Definitions.hex_ad.hex_77.Def_Scott1980_Neighborhood_Theorem88k
import Definitions.hex_24.hex_64.Def_Scott1980_Neighborhood_Theorem88l
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α} (P : ComputablePresentation V)
  (qChar cons : ℕ → ℕ)
variable {P qChar cons}
variable (P qChar cons)

theorem Scott1980.Neighborhood.D_inter_primrec : Nat.Primrec (fun t => D_inter t.unpair.1 t.unpair.2) := by sorry
