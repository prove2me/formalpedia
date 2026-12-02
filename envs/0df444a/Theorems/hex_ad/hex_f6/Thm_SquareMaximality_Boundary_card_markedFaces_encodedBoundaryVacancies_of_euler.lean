-- Prove2me | Theorems.hex_ad.hex_f6.Thm_SquareMaximality_Boundary_card_markedFaces_encodedBoundaryVacancies_of_euler
-- name    : SquareMaximality.Boundary.card_markedFaces_encodedBoundaryVacancies_of_euler
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:27:34.177621+00:00
-- url     : https://prove2.me/theorems/adf64805-2e3f-5c9f-ac3e-64456161403e
-- title:
--   Boundary: card marked Faces encoded Boundary Vacancies of euler
-- statement:
--   The marked-face identity now depends only on the scalar planar Euler
--   equality; the formerly bundled spanning-tree/cotree certificate has been
--   eliminated.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Cellulation.lean#L683-L697
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Cellulation.lean#L683-L697

import Definitions.hex_01.hex_47.Def_SquareMaximality_Boundary_MarkedCount
import Definitions.hex_a5.hex_b5.Def_SquareMaximality_Boundary_Cellulation
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Multigraph
noncomputable section

theorem SquareMaximality.Boundary.card_markedFaces_encodedBoundaryVacancies_of_euler
    {R S : ℕ} {A : Finset Point}
    (hHull : IsRectHull A 0 0 (R + 1) (S + 1))
    (hconn : (inducedGrid A).Connected)
    (heuler : EncodedBoundaryEulerIdentity R S A) :
    (markedFaces R S
      (boundaryVacancies R S (encodedVacancies R S A))).card =
      (boundaryVacancies R S (encodedVacancies R S A)).card +
        horizontalInternalRunCount R S
          (boundaryVacancies R S (encodedVacancies R S A)) +
        verticalInternalRunCount R S
          (boundaryVacancies R S (encodedVacancies R S A)) := by sorry
