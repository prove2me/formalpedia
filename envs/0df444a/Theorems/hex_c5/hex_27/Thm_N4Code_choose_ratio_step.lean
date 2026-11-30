-- Prove2me | Theorems.hex_c5.hex_27.Thm_N4Code_choose_ratio_step
-- name    : N4Code.choose_ratio_step
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:19:27.85798+00:00
-- url     : https://prove2.me/theorems/c527ed47-0570-5d44-bc2b-38db6f61aae1
-- title:
--   N4 Code: choose ratio step
-- statement:
--   `lemma:cli1` (Lemma 28): support lemmas for the refined binomial inequality.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4980-L4988
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4980-L4988

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000

theorem N4Code.choose_ratio_step (n m : ℕ) (hm : m < n) :
    ((Nat.choose n (m + 1) : ℚ) / Nat.choose n m) = ((n : ℚ) - m) / (m + 1) := by sorry
