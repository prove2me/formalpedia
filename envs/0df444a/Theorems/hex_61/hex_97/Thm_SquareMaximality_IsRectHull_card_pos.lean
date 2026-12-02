-- Prove2me | Theorems.hex_61.hex_97.Thm_SquareMaximality_IsRectHull_card_pos
-- name    : SquareMaximality.IsRectHull.card_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:57:39.206692+00:00
-- url     : https://prove2.me/theorems/61975e7c-c728-5f41-9263-e361d3b448ed
-- title:
--   Is Rect Hull: card pos
-- statement:
--   A set admitting a rectangular hull has positive cardinality.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Hull.lean#L24-L28
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Hull.lean#L24-L28

import Definitions.hex_eb.hex_b6.Def_SquareMaximality_Geometry
import Definitions.hex_e2.hex_ff.Def_SquareMaximality_Hull
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality

theorem SquareMaximality.IsRectHull.card_pos
    {S : Finset Point} {a b : ℤ} {r s : ℕ}
    (hHull : IsRectHull S a b r s) :
    0 < S.card := by sorry
