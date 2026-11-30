-- Prove2me | Theorems.hex_93.hex_b7.Thm_N4Code_perm3_cases
-- name    : N4Code.perm3_cases
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:22:24.326895+00:00
-- url     : https://prove2.me/theorems/93b73e65-b19d-4c80-8a5f-51537eba6003
-- title:
--   N4 Code: perm3 cases
-- statement:
--   Three distinct values in {3,5,6} are a permutation of (3,5,6).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8840-L8852
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8840-L8852

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.perm3_cases {s3 s5 s6 : ℕ} (h3 : s3 = 3 ∨ s3 = 5 ∨ s3 = 6)
    (h5 : s5 = 3 ∨ s5 = 5 ∨ s5 = 6) (h6 : s6 = 3 ∨ s6 = 5 ∨ s6 = 6)
    (h35 : s3 ≠ s5) (h36 : s3 ≠ s6) (h56 : s5 ≠ s6) :
    (s3 = 3 ∧ s5 = 5 ∧ s6 = 6) ∨ (s3 = 3 ∧ s5 = 6 ∧ s6 = 5) ∨
    (s3 = 5 ∧ s5 = 3 ∧ s6 = 6) ∨ (s3 = 5 ∧ s5 = 6 ∧ s6 = 3) ∨
    (s3 = 6 ∧ s5 = 3 ∧ s6 = 5) ∨ (s3 = 6 ∧ s5 = 5 ∧ s6 = 3) := by sorry
