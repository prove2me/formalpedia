-- Prove2me | Theorems.hex_75.hex_c6.Thm_N4Code_count0_equiv
-- name    : N4Code.count0_equiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:22:24.262879+00:00
-- url     : https://prove2.me/theorems/75c6a645-6d0d-54a1-a547-68ec56c66f1f
-- title:
--   N4 Code: count0 equiv
-- statement:
--   Equivalence between linear codes preserves the number of zero columns.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8830-L8837
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8830-L8837

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.count0_equiv {n : ℕ} {C C' : Code n} (hC : IsLinear C) (hC' : IsLinear C')
    (h : Equivalent C C') : count C 0 = count C' 0 := by sorry
