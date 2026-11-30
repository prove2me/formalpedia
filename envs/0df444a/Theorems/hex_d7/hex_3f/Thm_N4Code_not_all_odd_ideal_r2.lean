-- Prove2me | Theorems.hex_d7.hex_3f.Thm_N4Code_not_all_odd_ideal_r2
-- name    : N4Code.not_all_odd_ideal_r2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:22:34.169237+00:00
-- url     : https://prove2.me/theorems/d73fa15d-bd0d-5e06-864b-868a1fc0cbdb
-- title:
--   N4 Code: not all odd ideal r2
-- statement:
--   The ideal C(k,k,k−1) never has all of |3|,|5|,|6| odd.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L9464-L9472
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L9464-L9472

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.not_all_odd_ideal_r2 {k : ℕ} (hk : 1 ≤ k) :
    ¬ (Odd k ∧ Odd k ∧ Odd (k - 1)) := by sorry
