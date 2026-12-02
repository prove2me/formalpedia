-- Prove2me | Theorems.hex_61.hex_cf.Thm_SquareMaximality_ClosedWalk_closedWords_spanX_add_one_sum_even
-- name    : SquareMaximality.ClosedWalk.closedWords_spanX_add_one_sum_even
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:38:00.300158+00:00
-- url     : https://prove2.me/theorems/61cf7778-3a4e-574e-8748-0c70a5bae34d
-- title:
--   Closed Walk: closed Words span X add one sum even
-- statement:
--   Exact finite closed-word horizontal-span coefficient identity.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneMarked.lean#L191-L207
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneMarked.lean#L191-L207

import Definitions.hex_de.hex_90.Def_SquareMaximality_ClosedWalk_VerticalCount
import Definitions.hex_2b.hex_2c.Def_SquareMaximality_ClosedWalk_PlaneMarked
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.closedWords_spanX_add_one_sum_even (a : ℕ) :
    ∑ ω ∈ closedWords (2 * a), (spanX ω + 1) =
      Nat.choose (2 * (2 * a)) (2 * a) := by sorry
