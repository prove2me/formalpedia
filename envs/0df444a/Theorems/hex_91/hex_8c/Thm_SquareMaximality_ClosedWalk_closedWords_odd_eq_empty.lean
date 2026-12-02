-- Prove2me | Theorems.hex_91.hex_8c.Thm_SquareMaximality_ClosedWalk_closedWords_odd_eq_empty
-- name    : SquareMaximality.ClosedWalk.closedWords_odd_eq_empty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:19:45.955127+00:00
-- url     : https://prove2.me/theorems/918cde71-7d89-5592-8dc4-ec43ce7409d5
-- title:
--   Closed Walk: closed Words odd eq empty
-- statement:
--   There is no closed nearest-neighbour word of odd length.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Counts.lean#L150-L155
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Counts.lean#L150-L155

import Definitions.hex_d8.hex_38.Def_SquareMaximality_ClosedWalk_Basic
import Definitions.hex_32.hex_63.Def_SquareMaximality_ClosedWalk_Counts
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.closedWords_odd_eq_empty (a : ℕ) : closedWords (2 * a + 1) = ∅ := by sorry
