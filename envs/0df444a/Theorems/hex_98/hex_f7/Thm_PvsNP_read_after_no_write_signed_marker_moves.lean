-- Prove2me | Theorems.hex_98.hex_f7.Thm_PvsNP_read_after_no_write_signed_marker_moves
-- name    : PvsNP.read_after_no_write_signed_marker_moves
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T02:09:02.442403+00:00
-- url     : https://prove2.me/theorems/98f75810-591a-53c2-8225-52ed2e783fa2
-- title:
--   Signed origin reads on a native work tape containing one marker
-- statement:
--   In the native universal work-tape zipper, initialize the head at position zero and place one marker at the origin, with every other cell blank. Apply any finite list of head moves with no writes. The final read is the marker precisely at signed head position zero, and is blank at every other head position.
-- source:
--   An invariant of the tape zipper in the platform definition Turing.MultiTapeTM.Universal.Tape.

import Mathlib
import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic

theorem PvsNP.read_after_no_write_signed_marker_moves (marker : ℕ) (moves : List SignType) :
    let tape := moves.foldl
      (fun tape direction => tape.apply (none, direction)) (⟨0, [], [some marker]⟩ : Turing.MultiTapeTM.Universal.Tape)
    tape.read = if tape.head = 0 then some marker else none := by sorry
