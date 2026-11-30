-- Prove2me | Theorems.hex_51.hex_1f.Thm_N4Code_pair3_cases
-- name    : N4Code.pair3_cases
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:22:29.490368+00:00
-- url     : https://prove2.me/theorems/511fd3c6-67f3-4aca-922e-12104538ac43
-- title:
--   N4 Code: pair3 cases
-- statement:
--   Two distinct values in {3,5,6}.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8855-L8863
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8855-L8863

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.pair3_cases {s5 s6 : ℕ} (h5 : s5 = 3 ∨ s5 = 5 ∨ s5 = 6)
    (h6 : s6 = 3 ∨ s6 = 5 ∨ s6 = 6) (h56 : s5 ≠ s6) :
    (s5 = 3 ∧ s6 = 5) ∨ (s5 = 3 ∧ s6 = 6) ∨ (s5 = 5 ∧ s6 = 3) ∨
    (s5 = 5 ∧ s6 = 6) ∨ (s5 = 6 ∧ s6 = 3) ∨ (s5 = 6 ∧ s6 = 5) := by sorry
