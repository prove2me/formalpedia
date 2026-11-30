-- Prove2me | Theorems.hex_54.hex_5f.Thm_N4Code_linear_compare_case2
-- name    : N4Code.linear_compare_case2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:18:43.772671+00:00
-- url     : https://prove2.me/theorems/545f4466-3389-4103-80f6-9145e8ff9a93
-- title:
--   N4 Code: linear compare case2
-- statement:
--   Case 2 of `thm:linearcompare` (Theorem 12): n3, n5, n6 same parity ⇒ n3=1 equal,
--   n3 ≥ 2 strict.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3489-L3517
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3489-L3517

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linear_compare_case2 {n3 n5 n6 : ℕ} (hn3 : n3 > 0) (h : SameParity n3 n5 n6) :
    (n3 = 1 → UniversalEqual (replaceColumn (linearCode n3 n5 n6) ⟨0, by omega⟩ col5)
      (linearCode n3 n5 n6)) ∧
    (n3 ≥ 2 → UniversalStrictBetter (replaceColumn (linearCode n3 n5 n6) ⟨0, by omega⟩ col5)
      (linearCode n3 n5 n6)) := by sorry
