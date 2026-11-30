-- Prove2me | Theorems.hex_aa.hex_7b.Thm_Scott1980_Neighborhood_hcover
-- name    : Scott1980.Neighborhood.hcover
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:54:27.62548+00:00
-- url     : https://prove2.me/theorems/aa7bcc3d-ce7c-5bcd-8ce7-b15c780319c7
-- title:
--   Neighborhood: hcover
-- statement:
--   The Neighborhood construction uses the hcover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88b.lean#L98-L105
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88b.lean#L98-L105

import Definitions.hex_da.hex_40.Def_Scott1980_Neighborhood_DAtomDecidable
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.hcover : ∀ S, D.mem S ↔ ∃ n, S = e P n := by sorry
