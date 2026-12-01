-- Prove2me | Theorems.hex_75.hex_44.Thm_HodgeChi_fano_iff
-- name    : HodgeChi.fano_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:05:05.865164+00:00
-- url     : https://prove2.me/theorems/75442ec2-2fd9-5aae-85ee-1ef7d833de27
-- title:
--   Hodge Chi: fano iff
-- statement:
--   FANO: h^{n,0} = 0 ⟺ d ≤ n+1 (m < n+1).
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/HodgeMathlib.lean#L78-L79
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/HodgeMathlib.lean#L78-L79

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib
set_option autoImplicit true
open HodgeChi

theorem HodgeChi.fano_iff (m n : ℕ) : pg m n = 0 ↔ m < n + 1 := by sorry
