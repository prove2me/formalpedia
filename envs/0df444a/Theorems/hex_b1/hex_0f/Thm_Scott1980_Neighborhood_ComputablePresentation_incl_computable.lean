-- Prove2me | Theorems.hex_b1.hex_0f.Thm_Scott1980_Neighborhood_ComputablePresentation_incl_computable
-- name    : Scott1980.Neighborhood.ComputablePresentation.incl_computable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:56:57.186348+00:00
-- url     : https://prove2.me/theorems/b10f5095-45b1-53fa-9831-fbe84a5c61ad
-- title:
--   Computable Presentation: incl computable
-- statement:
--   **Scott's biconditional after 7.1.** "The inclusion relation between neighbourhoods is itself
--   decidable in terms of the indices", because `Xₙ ⊆ Xₘ ↔ Xₙ ∩ Xₘ = Xₙ`. We obtain the decision by
--   reindexing `(n, m) ↦ (n, m, n)` into relation (i).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition71.lean#L118-L121
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition71.lean#L118-L121

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*}
open Scott1980.Neighborhood.ComputablePresentation
variable {V : NeighborhoodSystem α} (P : ComputablePresentation V)

theorem Scott1980.Neighborhood.ComputablePresentation.incl_computable : RecDecidable₂ (fun n m => P.X n ⊆ P.X m) := by sorry
