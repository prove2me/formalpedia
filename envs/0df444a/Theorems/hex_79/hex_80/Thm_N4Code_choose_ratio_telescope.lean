-- Prove2me | Theorems.hex_79.hex_80.Thm_N4Code_choose_ratio_telescope
-- name    : N4Code.choose_ratio_telescope
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:19:30.593056+00:00
-- url     : https://prove2.me/theorems/798014f8-ddb1-4273-a034-f2a0f2b4751d
-- title:
--   N4 Code: choose ratio telescope
-- statement:
--   The N4 Code construction uses the choose ratio telescope property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4990-L5014
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4990-L5014

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000

theorem N4Code.choose_ratio_telescope (n m Δ : ℕ) (h : m + Δ ≤ n) :
    (∏ j ∈ Finset.range Δ, ((Nat.choose n (m + j + 1) : ℚ) / Nat.choose n (m + j))) =
      (Nat.choose n (m + Δ) : ℚ) / Nat.choose n m := by sorry
