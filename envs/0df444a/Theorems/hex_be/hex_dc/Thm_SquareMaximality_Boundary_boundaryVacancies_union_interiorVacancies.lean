-- Prove2me | Theorems.hex_be.hex_dc.Thm_SquareMaximality_Boundary_boundaryVacancies_union_interiorVacancies
-- name    : SquareMaximality.Boundary.boundaryVacancies_union_interiorVacancies
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:22:27.985578+00:00
-- url     : https://prove2.me/theorems/bedc69db-d234-5d88-97f3-1fed3941cad3
-- title:
--   Boundary: boundary Vacancies union interior Vacancies
-- statement:
--   The Boundary construction uses the boundary Vacancies union interior Vacancies property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/King.lean#L100-L105
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/King.lean#L100-L105

import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary

theorem SquareMaximality.Boundary.boundaryVacancies_union_interiorVacancies
    (R S : ℕ) (V : Finset LatticePoint) :
    boundaryVacancies R S V ∪ interiorVacancies R S V = V := by sorry
