-- Prove2me | Theorems.hex_ca.hex_10.Thm_N4Code_c0_counts_perm
-- name    : N4Code.c0_counts_perm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:22:40.332775+00:00
-- url     : https://prove2.me/theorems/ca104f3d-d3ca-5a61-aac7-8a8083622c7f
-- title:
--   N4 Code: c0 counts perm
-- statement:
--   `thm:linearopt` (Theorem 2) C0 case: if `C'` has only types 0,5,6 with |3| = 0 and
--   |5|,|6| odd, then the counts of `C` (equivalent to `C'`) have exactly one
--   zero component and the other two are odd.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L9509-L9551
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L9509-L9551

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.c0_counts_perm {n : ℕ} {C C' : Code n} (hC : IsLinear C) (hC' : IsLinear C')
    (h : Equivalent C C') (h3 : count C' 3 = 0)
    (h5 : Odd (count C' 5)) (h6 : Odd (count C' 6)) :
    (count C 3 = 0 ∧ Odd (count C 5) ∧ Odd (count C 6)) ∨
    (count C 5 = 0 ∧ Odd (count C 3) ∧ Odd (count C 6)) ∨
    (count C 6 = 0 ∧ Odd (count C 3) ∧ Odd (count C 5)) := by sorry
