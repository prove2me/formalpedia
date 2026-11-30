-- Prove2me | Theorems.hex_64.hex_15.Thm_N4Code_linear_zero_count_not_optimal
-- name    : N4Code.linear_zero_count_not_optimal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:43.173907+00:00
-- url     : https://prove2.me/theorems/6415a05c-8ba6-4157-aa4a-e466afc3c8ca
-- title:
--   N4 Code: linear zero count not optimal
-- statement:
--   A linear code with counts (a,b,c), n odd > 3 and b = 0 or c = 0 is
--   strictly dominated by the canonical optimal linear code.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L773-L878
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean#L773-L878

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linear_zero_count_not_optimal {n : ℕ} (hn : 3 < n) (hodd : Odd n) {a b c : ℕ}
    (hsum : a + b + c = n) (hpos : (0 < a ∧ 0 < b) ∨ (0 < a ∧ 0 < c) ∨ (0 < b ∧ 0 < c))
    (hzero : b = 0 ∨ c = 0) :
    ∃ O : Code n, IsLinear O ∧ UniversalStrictBetter O (linCode a b c hsum) := by sorry
