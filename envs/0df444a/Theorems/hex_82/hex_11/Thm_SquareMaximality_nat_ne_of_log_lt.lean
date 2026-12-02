-- Prove2me | Theorems.hex_82.hex_11.Thm_SquareMaximality_nat_ne_of_log_lt
-- name    : SquareMaximality.nat_ne_of_log_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:56:40.915313+00:00
-- url     : https://prove2.me/theorems/8211a457-ce7c-5411-8618-b8ec0d72cc64
-- title:
--   Square Maximality: nat ne of log lt
-- statement:
--   Consequently a strict logarithmic comparison rules out equality.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Logic.lean#L82-L85
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Logic.lean#L82-L85

import Mathlib
import Definitions.hex_88.hex_3c.Def_SquareMaximality_Logic
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality

theorem SquareMaximality.nat_ne_of_log_lt {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hlog : Real.log (m : ℝ) < Real.log (n : ℝ)) :
    m ≠ n := by sorry
