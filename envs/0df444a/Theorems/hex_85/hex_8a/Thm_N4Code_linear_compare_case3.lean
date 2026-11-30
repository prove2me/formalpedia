-- Prove2me | Theorems.hex_85.hex_8a.Thm_N4Code_linear_compare_case3
-- name    : N4Code.linear_compare_case3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:20:04.111792+00:00
-- url     : https://prove2.me/theorems/858a9e46-2e75-4c0b-95a7-4c977fe5be1a
-- title:
--   N4 Code: linear compare case3
-- statement:
--   Case 3 of `thm:linearcompare` (Theorem 12): when `n5 ≤ min(n3,n6)` and
--   `n3−1, n5, n6` have the same parity, `n3 = n5+1` gives equality and
--   `n3 > n5+1` gives a strict improvement.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5735-L5820
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5735-L5820

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.linear_compare_case3 {n3 n5 n6 : ℕ} (hn3 : n3 > 0)
    (h53 : n5 ≤ n3) (h56 : n5 ≤ n6) (hpar : SameParity (n3 - 1) n5 n6) :
    (n3 = n5 + 1 → UniversalEqual (replaceColumn (linearCode n3 n5 n6) ⟨0, by omega⟩ col5)
      (linearCode n3 n5 n6)) ∧
    (n3 > n5 + 1 → UniversalStrictBetter (replaceColumn (linearCode n3 n5 n6) ⟨0, by omega⟩ col5)
      (linearCode n3 n5 n6)) := by sorry
