-- Prove2me | Theorems.hex_50.hex_e1.Thm_SquareMaximality_Boundary_encodedVacancies_subset_grid
-- name    : SquareMaximality.Boundary.encodedVacancies_subset_grid
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:23:07.782874+00:00
-- url     : https://prove2.me/theorems/50e1702a-4f58-58fe-8a86-de78c2d8f82d
-- title:
--   Boundary: encoded Vacancies subset grid
-- statement:
--   Encoded vacancies lie in their displayed natural-coordinate grid.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/KingRuns.lean#L348-L352
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/KingRuns.lean#L348-L352

import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
import Definitions.hex_80.hex_50.Def_SquareMaximality_Boundary_SlidingInjection
import Definitions.hex_ea.hex_c8.Def_SquareMaximality_Boundary_KingRuns
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows

theorem SquareMaximality.Boundary.encodedVacancies_subset_grid (R S : ℕ) (A : Finset Point) :
    encodedVacancies R S A ⊆ grid R S := by sorry
