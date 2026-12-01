-- Prove2me | Theorems.hex_a3.hex_89.Thm_HodgeChi_cota_le_pg
-- name    : HodgeChi.cota_le_pg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:05:46.77683+00:00
-- url     : https://prove2.me/theorems/a389a9b6-4442-5f22-a044-4bd88ae56c51
-- title:
--   Hodge Chi: cota le pg
-- statement:
--   d−3 ≤ p_g(d) para TODO d≥3 (m=d−1≥2): la cota se alcanza, nunca se
--       excede. Inducción con la regla de Pascal (`choose_succ_succ'`).
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/HodgeMathlib.lean#L319-L326
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/HodgeMathlib.lean#L319-L326

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib
set_option autoImplicit true
open HodgeChi

theorem HodgeChi.cota_le_pg (m : ℕ) (hm : 2 ≤ m) : m - 2 ≤ pg m 2 := by sorry
