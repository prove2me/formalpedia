-- Prove2me | Theorems.hex_4c.hex_b6.Thm_SquareMaximality_ClosedWalk_bridgeSubtype_visited_sum
-- name    : SquareMaximality.ClosedWalk.bridgeSubtype_visited_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:29:58.282153+00:00
-- url     : https://prove2.me/theorems/4cb6546f-3a2d-5dbf-af6b-42e704ea5eb4
-- title:
--   Closed Walk: bridge Subtype visited sum
-- statement:
--   Sum over the bridge subtype of the number of visited levels.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Span.lean#L110-L113
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Span.lean#L110-L113

import Definitions.hex_dc.hex_7a.Def_SquareMaximality_ClosedWalk_Marked
import Definitions.hex_4f.hex_f0.Def_SquareMaximality_ClosedWalk_Span
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.bridgeSubtype_visited_sum (a : ℕ) :
    (∑ γ : { γ : OneWord (2 * a) // IsBridge γ }, (oneVisited γ.1).card) =
      2 ^ (2 * a) := by sorry
