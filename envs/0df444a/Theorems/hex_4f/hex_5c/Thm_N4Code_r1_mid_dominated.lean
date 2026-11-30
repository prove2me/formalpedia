-- Prove2me | Theorems.hex_4f.hex_5c.Thm_N4Code_r1_mid_dominated
-- name    : N4Code.r1_mid_dominated
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:21:11.049068+00:00
-- url     : https://prove2.me/theorems/4f5c4021-b8db-4ed5-b2bb-04ee75c64966
-- title:
--   N4 Code: r1 mid dominated
-- statement:
--   `thm:linearopt` (Theorem 2) n = 3k+1 base: C(k+2,k,k−1) strictly dominates
--   C(k+1,k+1,k−1).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7845-L7871
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7845-L7871

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.r1_mid_dominated {k n : ℕ} (hk : 1 ≤ k) (hn : n = k + 1 + k + k)
    (hsum : (k + 1) + (k + 1) + (k - 1) = n) :
    UniversalStrictBetter (linCode (k + 2) k (k - 1) (by omega))
      (linCode (k + 1) (k + 1) (k - 1) hsum) := by sorry
