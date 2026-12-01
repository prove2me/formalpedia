-- Prove2me | Theorems.hex_a9.hex_a6.Thm_HodgeChi_chi_n2_cerrada
-- name    : HodgeChi.chi_n2_cerrada
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:04:56.762194+00:00
-- url     : https://prove2.me/theorems/a9a61845-9965-53f3-8d25-693f5cc01e86
-- title:
--   Hodge Chi: chi n2 cerrada
-- statement:
--   n=2, forma cerrada = binomial: ((1−d)⁴ − 1) + 4d = (d³ − 4d² + 6d)·d.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/HodgeMathlib.lean#L24-L25
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/HodgeMathlib.lean#L24-L25

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib
set_option autoImplicit true
open HodgeChi

theorem HodgeChi.chi_n2_cerrada (d : ℚ) :
    (1 - d) ^ 4 - 1 + 4 * d = (d ^ 3 - 4 * d ^ 2 + 6 * d) * d := by sorry
