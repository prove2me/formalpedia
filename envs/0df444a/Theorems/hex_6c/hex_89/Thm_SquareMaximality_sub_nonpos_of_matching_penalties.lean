-- Prove2me | Theorems.hex_6c.hex_89.Thm_SquareMaximality_sub_nonpos_of_matching_penalties
-- name    : SquareMaximality.sub_nonpos_of_matching_penalties
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:56:20.863918+00:00
-- url     : https://prove2.me/theorems/6c89fad5-7139-5b68-b6f9-5ae96b8d56e2
-- title:
--   Square Maximality: sub nonpos of matching penalties
-- statement:
--   Difference form of `le_of_matching_penalties`.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Logic.lean#L26-L29
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Logic.lean#L26-L29

import Mathlib
import Definitions.hex_88.hex_3c.Def_SquareMaximality_Logic
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
variable {a b c κ d : ℝ}

theorem SquareMaximality.sub_nonpos_of_matching_penalties
    (hab : a - b ≤ -κ * d) (hbc : b - c ≤ κ * d) :
    a - c ≤ 0 := by sorry
