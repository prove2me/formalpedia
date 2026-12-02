-- Prove2me | Theorems.hex_68.hex_0a.Thm_SquareMaximality_Boundary_interiorComponent_subset_interiorVacancies
-- name    : SquareMaximality.Boundary.interiorComponent_subset_interiorVacancies
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:23:56.183827+00:00
-- url     : https://prove2.me/theorems/680a9ba7-6fda-5bf7-9de7-1173cd4ac45e
-- title:
--   Boundary: interior Component subset interior Vacancies
-- statement:
--   The Boundary construction uses the interior Component subset interior Vacancies property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Components.lean#L56-L73
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Components.lean#L56-L73

import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
import Definitions.hex_b5.hex_1f.Def_SquareMaximality_Boundary_Components
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open SimpleGraph

theorem SquareMaximality.Boundary.interiorComponent_subset_interiorVacancies
    (R S : ℕ) (V : Finset LatticePoint)
    (c : InteriorComponentIndex R S V) :
    interiorComponent R S V c ⊆ interiorVacancies R S V := by sorry
