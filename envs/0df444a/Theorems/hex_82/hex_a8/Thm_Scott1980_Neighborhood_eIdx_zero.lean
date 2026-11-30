-- Prove2me | Theorems.hex_82.hex_a8.Thm_Scott1980_Neighborhood_eIdx_zero
-- name    : Scott1980.Neighborhood.eIdx_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:04:04.148398+00:00
-- url     : https://prove2.me/theorems/82a82b0c-5f3d-5500-b84d-7e71e45625f8
-- title:
--   Neighborhood: e Idx zero
-- statement:
--   The Neighborhood construction uses the e Idx zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88b.lean#L46-L46
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88b.lean#L46-L46

import Definitions.hex_da.hex_40.Def_Scott1980_Neighborhood_DAtomDecidable
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.eIdx_zero : eIdx P 0 = P.masterIdx := by sorry
