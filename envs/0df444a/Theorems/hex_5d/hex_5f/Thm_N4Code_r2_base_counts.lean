-- Prove2me | Theorems.hex_5d.hex_5f.Thm_N4Code_r2_base_counts
-- name    : N4Code.r2_base_counts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:21:38.058521+00:00
-- url     : https://prove2.me/theorems/5d5ff7f0-e387-4da0-adc2-c114c8645465
-- title:
--   N4 Code: r2 base counts
-- statement:
--   Sorted counts with spread ≤ 1 and sum 3k−1 are exactly (k,k,k−1).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8126-L8153
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8126-L8153

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.r2_base_counts {A B C k : ℕ} (hk : 1 ≤ k) (hord : C ≤ B ∧ B ≤ A)
    (hsum : A + B + C = k + k + (k - 1)) (hsp : A - C ≤ 1) :
    A = k ∧ B = k ∧ C = k - 1 := by sorry
