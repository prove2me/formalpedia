-- Prove2me | Theorems.hex_99.hex_94.Thm_SquareMaximality_ne_of_matching_penalties
-- name    : SquareMaximality.ne_of_matching_penalties
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:56:22.338598+00:00
-- url     : https://prove2.me/theorems/99946960-6318-5bc4-99d6-acf012c04fc3
-- title:
--   Square Maximality: ne of matching penalties
-- statement:
--   Equality is impossible when one of the matching estimates is strict.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Logic.lean#L50-L53
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Logic.lean#L50-L53

import Mathlib
import Definitions.hex_88.hex_3c.Def_SquareMaximality_Logic
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
variable {a b c κ d : ℝ}

theorem SquareMaximality.ne_of_matching_penalties
    (hab : a - b ≤ -κ * d) (hbc : b - c < κ * d) :
    a ≠ c := by sorry
