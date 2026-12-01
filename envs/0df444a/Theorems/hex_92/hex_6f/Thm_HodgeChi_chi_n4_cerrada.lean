-- Prove2me | Theorems.hex_92.hex_6f.Thm_HodgeChi_chi_n4_cerrada
-- name    : HodgeChi.chi_n4_cerrada
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:05:05.97914+00:00
-- url     : https://prove2.me/theorems/926f4ca8-b158-5047-b8ee-05cc89e9c984
-- title:
--   Hodge Chi: chi n4 cerrada
-- statement:
--   n=4 (4-folds): binomial 15d − 20d² + 15d³ − 6d⁴ + d⁵.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/HodgeMathlib.lean#L32-L34
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/HodgeMathlib.lean#L32-L34

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib
set_option autoImplicit true
open HodgeChi

theorem HodgeChi.chi_n4_cerrada (d : ℚ) :
    (1 - d) ^ 6 - 1 + 6 * d =
      (15 * d - 20 * d ^ 2 + 15 * d ^ 3 - 6 * d ^ 4 + d ^ 5) * d := by sorry
