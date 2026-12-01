-- Prove2me | Theorems.hex_97.hex_71.Thm_HodgeChi_chi_n3_cerrada
-- name    : HodgeChi.chi_n3_cerrada
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:04:51.141738+00:00
-- url     : https://prove2.me/theorems/9771c2d3-a6f3-5693-b2cd-9e1f3281c216
-- title:
--   Hodge Chi: chi n3 cerrada
-- statement:
--   n=3 (3-folds): binomial 10d − 10d² + 5d³ − d⁴; cerrada ((1−d)⁵−1)+5d, ·d.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/HodgeMathlib.lean#L28-L29
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/HodgeMathlib.lean#L28-L29

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib
set_option autoImplicit true
open HodgeChi

theorem HodgeChi.chi_n3_cerrada (d : ℚ) :
    (1 - d) ^ 5 - 1 + 5 * d = (10 * d - 10 * d ^ 2 + 5 * d ^ 3 - d ^ 4) * d := by sorry
