-- Prove2me | Theorems.hex_ae.hex_96.Thm_Scott1980_Neighborhood_Proposition77_gList_length
-- name    : Scott1980.Neighborhood.Proposition77.gList_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:02:21.84135+00:00
-- url     : https://prove2.me/theorems/ae96c3d2-aa34-54cd-bed9-3cfff99ba569
-- title:
--   Proposition77: g List length
-- statement:
--   The Proposition77 construction uses the g List length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition77.lean#L374-L377
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition77.lean#L374-L377

import Definitions.hex_0b.hex_41.Def_Scott1980_Neighborhood_Example61
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_6d.hex_ed.Def_Scott1980_Neighborhood_Proposition77
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive Example61
variable {α : Type*}
open Scott1980.Neighborhood.Proposition77
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.Proposition77.gList_length (step : ℕ → ℕ) (w : ℕ) : (gList step w).length = w := by sorry
