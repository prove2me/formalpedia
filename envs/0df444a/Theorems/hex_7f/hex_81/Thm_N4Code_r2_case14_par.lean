-- Prove2me | Theorems.hex_7f.hex_81.Thm_N4Code_r2_case14_par
-- name    : N4Code.r2_case14_par
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:07:11.377423+00:00
-- url     : https://prove2.me/theorems/7f81a8b3-ca65-5d66-9abf-2b03c0c9b1ca
-- title:
--   N4 Code: r2 case14 par
-- statement:
--   `thm:linearopt` (Theorem 2) case 1-4 (n = 3k−1): `SameParity a b (c+1)` follows when
--   the other three parity patterns fail.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7471-L7481
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L7471-L7481

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.r2_case14_par {a b c : ℕ} (hpar1 : ¬ SameParity a b c) (hpar2 : ¬ SameParity (a + 1) b c)
    (hpar3 : ¬ SameParity a (b + 1) c) : SameParity a b (c + 1) := by sorry
