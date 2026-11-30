-- Prove2me | Theorems.hex_b0.hex_2a.Thm_N4Code_spread_decrease_m1
-- name    : N4Code.spread_decrease_m1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:20:36.431811+00:00
-- url     : https://prove2.me/theorems/b02aa0d4-69b6-4158-aa79-ac91f90d7978
-- title:
--   N4 Code: spread decrease m1
-- statement:
--   The spread of the move `(a,b,c) ↦ (a−1,b,c+1)` decreases (n = 3k−1
--   descent, cases 1-1/1-2).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7337-L7358
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7337-L7358

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.spread_decrease_m1 {a b c : ℕ} (h1 : c ≤ b) (h2 : b ≤ a) (hsp : 2 ≤ a - c) :
    max (a - 1) (max b (c + 1)) - min (a - 1) (min b (c + 1)) < a - c := by sorry
