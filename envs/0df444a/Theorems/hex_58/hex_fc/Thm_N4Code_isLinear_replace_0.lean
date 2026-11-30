-- Prove2me | Theorems.hex_58.hex_fc.Thm_N4Code_isLinear_replace_0
-- name    : N4Code.isLinear_replace_0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:07:40.027829+00:00
-- url     : https://prove2.me/theorems/58fc6f55-915e-58db-8424-6a27e03ceb62
-- title:
--   N4 Code: is Linear replace 0
-- statement:
--   Replacing a zero column of a linear code by a type-3/5/6 column keeps the
--   code linear.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8279-L8301
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8279-L8301

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.isLinear_replace_0 {n : ℕ} (C : Code n) (hlin : IsLinear C) (t : Fin n) (h0 : C t = col0)
    (s' : Column) (hs' : colVal s' = 3 ∨ colVal s' = 5 ∨ colVal s' = 6) :
    IsLinear (replaceColumn C t s') := by sorry
