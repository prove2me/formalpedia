-- Prove2me | Theorems.hex_49.hex_3e.Thm_Scott1980_Neighborhood_DprimeU_isEffectivelyGiven
-- name    : Scott1980.Neighborhood.DprimeU_isEffectivelyGiven
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:16:31.485159+00:00
-- url     : https://prove2.me/theorems/493e17a7-3822-42d5-b2a3-ad3b3ef5083e
-- title:
--   Neighborhood: Dprime U is Effectively Given
-- statement:
--   **Theorem 8.8(b), Part 6.** If `D` is effectively given, then Theorem 8.8(a)'s own subsystem
--   `D'` (with `D ≅ᴰ D'` and `D' ◁ U`, from `isomorphic_DprimeU`/`DprimeU_subsystem`) is *also*
--   effectively given.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88c.lean#L224-L226
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88c.lean#L224-L226

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_46.hex_d1.Def_Scott1980_Neighborhood_Theorem88c
import Theorems.hex_aa.hex_7b.Thm_Scott1980_Neighborhood_hcover
import Theorems.hex_f4.hex_33.Thm_Scott1980_Neighborhood_he0

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.DprimeU_isEffectivelyGiven :
    (DprimeU D (e P) (hcover P) (he0 P)).IsEffectivelyGiven := by sorry
