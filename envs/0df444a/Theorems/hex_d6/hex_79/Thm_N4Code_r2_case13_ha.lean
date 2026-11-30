-- Prove2me | Theorems.hex_d6.hex_79.Thm_N4Code_r2_case13_ha
-- name    : N4Code.r2_case13_ha
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:20:39.823333+00:00
-- url     : https://prove2.me/theorems/d6798a21-c467-547f-bda2-43a8249e287a
-- title:
--   N4 Code: r2 case13 ha
-- statement:
--   `thm:linearopt` (Theorem 2) case 1-3 (n = 3k−1): `a ≥ c+3`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7386-L7411
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7386-L7411

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.r2_case13_ha {a b c k : ℕ} (hk : 1 ≤ k) (hcb : c ≤ b) (hba : b ≤ a)
    (hsum : a + b + c = k + k + (k - 1)) (hpar3 : SameParity a (b + 1) c)
    (hsp : 2 ≤ a - c) : c + 3 ≤ a := by sorry
