-- Prove2me | Theorems.hex_8f.hex_28.Thm_SquareMaximality_exists_isRectHull_of_card_pos
-- name    : SquareMaximality.exists_isRectHull_of_card_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:57:56.499807+00:00
-- url     : https://prove2.me/theorems/8f2845a6-18c7-5f82-99b9-e7f0a49643d5
-- title:
--   Square Maximality: exists is Rect Hull of card pos
-- statement:
--   Cardinality-positive form of `exists_isRectHull_of_nonempty`.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Hull.lean#L108-L111
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Hull.lean#L108-L111

import Definitions.hex_eb.hex_b6.Def_SquareMaximality_Geometry
import Definitions.hex_e2.hex_ff.Def_SquareMaximality_Hull
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality

theorem SquareMaximality.exists_isRectHull_of_card_pos
    (S : Finset Point) (hS : 0 < S.card) :
    ∃ a b : ℤ, ∃ r s : ℕ, IsRectHull S a b r s := by sorry
