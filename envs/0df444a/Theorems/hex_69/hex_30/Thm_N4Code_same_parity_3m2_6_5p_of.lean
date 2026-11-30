-- Prove2me | Theorems.hex_69.hex_30.Thm_N4Code_same_parity_3m2_6_5p_of
-- name    : N4Code.same_parity_3m2_6_5p_of
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:20:10.190443+00:00
-- url     : https://prove2.me/theorems/6930cc4f-e0ae-46d6-93b5-abe565c90906
-- title:
--   N4 Code: same parity 3m2 6 5p of
-- statement:
--   From `n3 ≡ n5+1 ≡ n6` derive `n3−2 ≡ n6 ≡ n5+1` (case 1, step 2).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L6012-L6041
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L6012-L6041

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.same_parity_3m2_6_5p_of {n3 n5 n6 : ℕ} (hn3 : 2 ≤ n3)
    (h : SameParity n3 (n5 + 1) n6) :
    SameParity (n3 - 2) n6 (n5 + 1) := by sorry
