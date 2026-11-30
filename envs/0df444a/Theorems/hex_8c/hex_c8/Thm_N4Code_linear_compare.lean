-- Prove2me | Theorems.hex_8c.hex_c8.Thm_N4Code_linear_compare
-- name    : N4Code.linear_compare
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:58:13.416829+00:00
-- url     : https://prove2.me/theorems/8cc83c7f-4e0a-4566-bc84-3e442fc1b0f5
-- title:
--   N4 Code: linear compare
-- statement:
--   Theorem `thm:linearcompare` (Theorem 12): comparing C(n3,n5,n6) with
--   C(n3−1,n5+1,n6).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L6549-L6582
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L6549-L6582

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.linear_compare (n3 n5 n6 : ℕ) (hn3 : n3 > 0) :
    let n := n3 + n5 + n6
    let C : Code n := linearCode n3 n5 n6
    let C' : Code n :=
      cast (congrArg Code (by omega : (n3 - 1) + (n5 + 1) + n6 = n))
        (linearCode (n3 - 1) (n5 + 1) n6)
    (SameParity n3 (n5 + 1) n6 → UniversalEqual C' C) ∧
      (SameParity n3 n5 n6 →
        (n3 = 1 → UniversalEqual C' C) ∧ (n3 ≥ 2 → UniversalStrictBetter C' C)) ∧
      (n5 ≤ n3 → n5 ≤ n6 → SameParity (n3 - 1) n5 n6 →
        (n3 = n5 + 1 → UniversalEqual C' C) ∧
          (n3 > n5 + 1 → UniversalStrictBetter C' C)) := by sorry
