-- Prove2me | Theorems.hex_5d.hex_e1.Thm_SquareMaximality_Boundary_closedPlacementCount_encodedBoundaryVacancies_le
-- name    : SquareMaximality.Boundary.closedPlacementCount_encodedBoundaryVacancies_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:40:02.780602+00:00
-- url     : https://prove2.me/theorems/5de1f2c6-4f1e-5c0d-aae0-96deca9e70ea
-- title:
--   Boundary: closed Placement Count encoded Boundary Vacancies le
-- statement:
--   The fixed-length charging bound for the canonical boundary-attached
--   vacancy set.  The sliding injection is already constructed, so this theorem
--   has no geometric hypothesis.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SeriesCharging.lean#L70-L86
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SeriesCharging.lean#L70-L86

import Definitions.hex_d6.hex_fd.Def_SquareMaximality_Boundary_WalkCharging
import Definitions.hex_23.hex_e4.Def_SquareMaximality_ClosedWalk_Symmetry
import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk

theorem SquareMaximality.Boundary.closedPlacementCount_encodedBoundaryVacancies_le
    (R S : ℕ) (A : Finset Point) (n : ℕ) :
    closedPlacementCount R S
      (boundaryVacancies R S (encodedVacancies R S A)) n ≤
      (boundaryVacancies R S (encodedVacancies R S A)).card *
          closedWordCount n +
        horizontalInternalRunCount R S
            (boundaryVacancies R S (encodedVacancies R S A)) *
          (∑ ω ∈ closedWords n, (spanX ω + 1)) +
        verticalInternalRunCount R S
            (boundaryVacancies R S (encodedVacancies R S A)) *
          (∑ ω ∈ closedWords n, (spanY ω + 1)) := by sorry
