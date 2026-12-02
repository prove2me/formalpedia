-- Prove2me | Theorems.hex_9b.hex_aa.Thm_SquareMaximality_le_of_matching_penalties
-- name    : SquareMaximality.le_of_matching_penalties
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:56:22.279173+00:00
-- url     : https://prove2.me/theorems/9baa4de5-0494-53fc-b094-25ad2a26516b
-- title:
--   Square Maximality: le of matching penalties
-- statement:
--   Two bounds with matching penalty terms imply the desired comparison.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Logic.lean#L20-L23
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Logic.lean#L20-L23

import Mathlib
import Definitions.hex_88.hex_3c.Def_SquareMaximality_Logic
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
variable {a b c κ d : ℝ}

theorem SquareMaximality.le_of_matching_penalties
    (hab : a - b ≤ -κ * d) (hbc : b - c ≤ κ * d) :
    a ≤ c := by sorry
