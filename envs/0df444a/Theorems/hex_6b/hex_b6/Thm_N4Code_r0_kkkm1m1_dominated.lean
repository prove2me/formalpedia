-- Prove2me | Theorems.hex_6b.hex_b6.Thm_N4Code_r0_kkkm1m1_dominated
-- name    : N4Code.r0_kkkm1m1_dominated
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:21:13.132595+00:00
-- url     : https://prove2.me/theorems/6bb6880b-83ed-5cdf-955a-75400763a9ad
-- title:
--   N4 Code: r0 kkkm1m1 dominated
-- statement:
--   `thm:linearopt` (Theorem 2) n = 3k base: C(k+1,k,k−1) strictly dominates
--   C(k+2,k−1,k−1).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7798-L7841
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7798-L7841

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.r0_kkkm1m1_dominated {k n : ℕ} (hk : 2 ≤ k) (hn : n = k + 1 + k + (k - 1))
    (hsum : (k + 2) + (k - 1) + (k - 1) = n) :
    UniversalStrictBetter (linCode (k + 1) k (k - 1) (by omega))
      (linCode (k + 2) (k - 1) (k - 1) hsum) := by sorry
