-- Prove2me | Theorems.hex_d9.hex_1c.Thm_HodgeChi_b3_par
-- name    : HodgeChi.b3_par
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:05:35.817503+00:00
-- url     : https://prove2.me/theorems/d91c382d-22b4-5a80-83f8-f58e67b4b6d9
-- title:
--   Hodge Chi: b3 par
-- statement:
--   b₃(d) = 4 − χ(d): también par para todo d, consecuencia directa.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/HodgeMathlib.lean#L152-L154
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/HodgeMathlib.lean#L152-L154

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib
set_option autoImplicit true
open HodgeChi

theorem HodgeChi.b3_par (d : Int) : Even (4 - chi3 d) := by sorry
