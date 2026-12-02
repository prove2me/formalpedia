-- Prove2me | Theorems.hex_da.hex_68.Thm_SquareMaximality_Boundary_card_markedFaces_eq_vacancies_add_internalRuns
-- name    : SquareMaximality.Boundary.card_markedFaces_eq_vacancies_add_internalRuns
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:24:47.543284+00:00
-- url     : https://prove2.me/theorems/da687af3-0c98-5f12-afac-6400b208fdbc
-- title:
--   Boundary: card marked Faces eq vacancies add internal Runs
-- statement:
--   Exact marked-face identity from the finite line counts and a planar
--   cellulation certificate.  The only geometric side conditions say that every
--   row and column has an occupied vertex.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/MarkedCount.lean#L531-L545
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/MarkedCount.lean#L531-L545

import Definitions.hex_81.hex_f5.Def_SquareMaximality_Boundary_Faces
import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
import Definitions.hex_a2.hex_af.Def_SquareMaximality_Multigraph_Trees
import Definitions.hex_01.hex_47.Def_SquareMaximality_Boundary_MarkedCount
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows
open Multigraph

theorem SquareMaximality.Boundary.card_markedFaces_eq_vacancies_add_internalRuns
    {R S : ℕ} {V : Finset LatticePoint}
    (hV : V ⊆ grid R S)
    (hrows : ∀ y ≤ S, row R V y ≠ line R)
    (hcols : ∀ x ≤ R, column S V x ≠ line S)
    (hcell : GridCellulationCertificate R S V) :
    (markedFaces R S V).card = V.card +
      horizontalInternalRunCount R S V + verticalInternalRunCount R S V := by sorry
