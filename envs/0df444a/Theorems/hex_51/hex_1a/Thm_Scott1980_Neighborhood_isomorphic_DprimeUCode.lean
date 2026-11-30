-- Prove2me | Theorems.hex_51.hex_1a.Thm_Scott1980_Neighborhood_isomorphic_DprimeUCode
-- name    : Scott1980.Neighborhood.isomorphic_DprimeUCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:21:01.191625+00:00
-- url     : https://prove2.me/theorems/511ac616-1824-5bd2-bf96-734b7ea45382
-- title:
--   Neighborhood: isomorphic Dprime UCode
-- statement:
--   **Theorem 8.8(b)(vii)(3), isomorphism half.** `D ≅ᴰ D''`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88e.lean#L454-L454
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88e.lean#L454-L454

import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
import Definitions.hex_46.hex_d1.Def_Scott1980_Neighborhood_Theorem88c
import Definitions.hex_e0.hex_36.Def_Scott1980_Neighborhood_Theorem88e
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.isomorphic_DprimeUCode : D ≅ᴰ DprimeUCode P := by sorry
