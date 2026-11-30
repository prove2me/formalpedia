-- Prove2me | Theorems.hex_62.hex_43.Thm_Scott1980_Neighborhood_UX_unionUX
-- name    : Scott1980.Neighborhood.UX_unionUX
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:04:28.307603+00:00
-- url     : https://prove2.me/theorems/62437012-24c1-501b-b095-c94e3a1c29e4
-- title:
--   Neighborhood: UX union UX
-- statement:
--   The Neighborhood construction uses the UX union UX property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L125-L132
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L125-L132

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.UX_unionUX (n m : ℕ) : UX (unionUX n m) = UX n ∪ UX m := by sorry
