-- Prove2me | Theorems.hex_7e.hex_36.Thm_N4Code_linear_compare_case1
-- name    : N4Code.linear_compare_case1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:18:35.506531+00:00
-- url     : https://prove2.me/theorems/7e3627e2-384b-4382-84eb-ea373a7e7c9f
-- title:
--   N4 Code: linear compare case1
-- statement:
--   Case 1 of `thm:linearcompare` (Theorem 12): n3, n5+1, n6 same parity ⇒ equal.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3414-L3434
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L3414-L3434

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.linear_compare_case1 {n3 n5 n6 : ℕ} (hn3 : n3 > 0)
    (h : SameParity n3 (n5 + 1) n6) :
    UniversalEqual (replaceColumn (linearCode n3 n5 n6) ⟨0, by omega⟩ col5)
      (linearCode n3 n5 n6) := by sorry
