-- Prove2me | Theorems.hex_93.hex_27.Thm_SquareMaximality_Boundary_hasSum_horizontalSpanEven
-- name    : SquareMaximality.Boundary.hasSum_horizontalSpanEven
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:40:04.552563+00:00
-- url     : https://prove2.me/theorems/9327c433-5551-50f8-a277-6d22e22e1b0b
-- title:
--   Boundary: has Sum horizontal Span Even
-- statement:
--   The Boundary construction uses the has Sum horizontal Span Even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SeriesCharging.lean#L134-L145
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SeriesCharging.lean#L134-L145

import Definitions.hex_d6.hex_fd.Def_SquareMaximality_Boundary_WalkCharging
import Definitions.hex_23.hex_e4.Def_SquareMaximality_ClosedWalk_Symmetry
import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk

theorem SquareMaximality.Boundary.hasSum_horizontalSpanEven :
    HasSum
      (fun a : ℕ =>
        ((∑ ω ∈ closedWords (2 * (a + 1)), (spanX ω + 1) : ℕ) : ℝ) /
          ((2 * (a + 1) : ℕ) * (4 : ℝ) ^ (2 * (a + 1))))
      (Real.log (4 / (1 + Real.sqrt 2))) := by sorry
