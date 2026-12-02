-- Prove2me | Theorems.hex_c1.hex_8b.Thm_SquareMaximality_ClosedWalk_card_verticalZero
-- name    : SquareMaximality.ClosedWalk.card_verticalZero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:34:24.385918+00:00
-- url     : https://prove2.me/theorems/c18b8959-4dfc-5e41-9f44-32f5cce0fc44
-- title:
--   Closed Walk: card vertical Zero
-- statement:
--   The exact count of words with zero vertical displacement.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/VerticalCount.lean#L70-L80
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/VerticalCount.lean#L70-L80

import Definitions.hex_90.hex_3d.Def_SquareMaximality_ClosedWalk_PlaneFirstHit
import Definitions.hex_de.hex_90.Def_SquareMaximality_ClosedWalk_VerticalCount
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.card_verticalZero (n : ℕ) :
    Fintype.card { ω : Word n // VerticalZero ω } = Nat.choose (2 * n) n := by sorry
