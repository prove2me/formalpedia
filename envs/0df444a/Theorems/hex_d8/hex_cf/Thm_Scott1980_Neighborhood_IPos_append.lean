-- Prove2me | Theorems.hex_d8.hex_cf.Thm_Scott1980_Neighborhood_IPos_append
-- name    : Scott1980.Neighborhood.IPos_append
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:04:10.477147+00:00
-- url     : https://prove2.me/theorems/d8cffd64-5a95-57d9-b9ab-f60878014d84
-- title:
--   Neighborhood: IPos append
-- statement:
--   `IPos` splits across list append (order/multiplicity are irrelevant to membership).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88b.lean#L139-L143
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88b.lean#L139-L143

import Definitions.hex_da.hex_40.Def_Scott1980_Neighborhood_DAtomDecidable
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.IPos_append {E : NeighborhoodSystem α} (Q : ComputablePresentation E) (l1 l2 : List ℕ) :
    IPos Q (l1 ++ l2) = IPos Q l1 ∩ IPos Q l2 := by sorry
