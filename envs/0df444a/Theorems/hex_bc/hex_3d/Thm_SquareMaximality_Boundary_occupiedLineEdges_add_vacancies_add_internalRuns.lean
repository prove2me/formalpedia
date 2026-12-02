-- Prove2me | Theorems.hex_bc.hex_3d.Thm_SquareMaximality_Boundary_occupiedLineEdges_add_vacancies_add_internalRuns
-- name    : SquareMaximality.Boundary.occupiedLineEdges_add_vacancies_add_internalRuns
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:22:51.57351+00:00
-- url     : https://prove2.me/theorems/bc3d23cc-f653-5dc3-8e2d-5926f530b4a6
-- title:
--   Boundary: occupied Line Edges add vacancies add internal Runs
-- statement:
--   Exact one-dimensional Euler identity.  The line must have at least one
--   occupied point; equivalently `B` is not the full line.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/MarkedCount.lean#L328-L343
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/MarkedCount.lean#L328-L343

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

theorem SquareMaximality.Boundary.occupiedLineEdges_add_vacancies_add_internalRuns
    (L : ℕ) (B : Finset ℕ) (hB : B ⊆ line L) (hne : B ≠ line L) :
    (occupiedLineEdgeStarts L B).card + B.card +
        (internalRunStarts L B).card = L := by sorry
