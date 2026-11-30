-- Prove2me | Theorems.hex_55.hex_9e.Thm_N4Code_not_all_odd_ideal_r1a
-- name    : N4Code.not_all_odd_ideal_r1a
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:22:38.912588+00:00
-- url     : https://prove2.me/theorems/559e673d-ffdb-5ef8-b3bb-5c73587d937b
-- title:
--   N4 Code: not all odd ideal r1a
-- statement:
--   The ideal C(k+1,k,k) never has all of |3|,|5|,|6| odd.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L9491-L9496
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L9491-L9496

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.not_all_odd_ideal_r1a {k : ℕ} (_hk : 1 ≤ k) :
    ¬ (Odd (k + 1) ∧ Odd k ∧ Odd k) := by sorry
