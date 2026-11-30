-- Prove2me | Theorems.hex_4d.hex_06.Thm_N4Code_r0_kkk_dominated
-- name    : N4Code.r0_kkk_dominated
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:21:12.49196+00:00
-- url     : https://prove2.me/theorems/4d061828-25d5-59cb-bab7-802e204a32a5
-- title:
--   N4 Code: r0 kkk dominated
-- statement:
--   `thm:linearopt` (Theorem 2) n = 3k base: C(k+1,k,k−1) strictly dominates C(k,k,k).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7784-L7794
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7784-L7794

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.r0_kkk_dominated {k n : ℕ} (hk : 2 ≤ k) (hn : n = k + 1 + k + (k - 1))
    (hsum : k + k + k = n) :
    UniversalStrictBetter (linCode (k + 1) k (k - 1) (by omega)) (linCode k k k hsum) := by sorry
