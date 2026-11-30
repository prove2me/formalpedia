-- Prove2me | Theorems.hex_4c.hex_91.Thm_Scott1980_Neighborhood_ComputablePresentation_eq_computable
-- name    : Scott1980.Neighborhood.ComputablePresentation.eq_computable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:56:55.304453+00:00
-- url     : https://prove2.me/theorems/4c91c0ac-170a-5991-b2a3-acbc0a70215b
-- title:
--   Computable Presentation: eq computable
-- statement:
--   **Equality of neighbourhoods is decidable** from the indices: `Xₙ = Xₘ ↔ Xₙ ⊆ Xₘ ∧ Xₘ ⊆ Xₙ`,
--   so equality is the conjunction of `incl_computable` with its swap.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition71.lean#L125-L129
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition71.lean#L125-L129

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

theorem Scott1980.Neighborhood.ComputablePresentation.eq_computable : RecDecidable₂ (fun n m => P.X n = P.X m) := by sorry
