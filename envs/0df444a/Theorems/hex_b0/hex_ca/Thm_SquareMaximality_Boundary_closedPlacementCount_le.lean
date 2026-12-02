-- Prove2me | Theorems.hex_b0.hex_ca.Thm_SquareMaximality_Boundary_closedPlacementCount_le
-- name    : SquareMaximality.Boundary.closedPlacementCount_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:40:19.268949+00:00
-- url     : https://prove2.me/theorems/b0ca2f71-876b-563a-a3a2-43fab09da786
-- title:
--   Boundary: closed Placement Count le
-- statement:
--   Sum the pointwise charging inequality over all closed words of a fixed
--   length.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SeriesCharging.lean#L39-L65
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SeriesCharging.lean#L39-L65

import Definitions.hex_d6.hex_fd.Def_SquareMaximality_Boundary_WalkCharging
import Definitions.hex_23.hex_e4.Def_SquareMaximality_ClosedWalk_Symmetry
import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk

theorem SquareMaximality.Boundary.closedPlacementCount_le
    (R S : ℕ) (V : Finset LatticePoint) (n : ℕ)
    (hV : V ⊆ grid R S)
    (hinj : ∀ ω ∈ closedWords n,
      SlidingWindowInjection R S (spanX ω + 1) V) :
    closedPlacementCount R S V n ≤
      V.card * closedWordCount n +
        horizontalInternalRunCount R S V *
          (∑ ω ∈ closedWords n, (spanX ω + 1)) +
        verticalInternalRunCount R S V *
          (∑ ω ∈ closedWords n, (spanY ω + 1)) := by sorry
