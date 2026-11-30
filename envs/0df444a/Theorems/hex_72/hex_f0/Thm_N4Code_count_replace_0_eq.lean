-- Prove2me | Theorems.hex_72.hex_f0.Thm_N4Code_count_replace_0_eq
-- name    : N4Code.count_replace_0_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:07:33.936428+00:00
-- url     : https://prove2.me/theorems/72f09a9d-7cdc-4710-a081-d83b1e69a83e
-- title:
--   N4 Code: count replace 0 eq
-- statement:
--   The N4 Code construction uses the count replace 0 eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8248-L8252
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L8248-L8252

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000

theorem N4Code.count_replace_0_eq {n : ℕ} (C : Code n) (t : Fin n) (s' : Column) (h0 : C t = col0)
    {i : ℕ} (hi0 : i ≠ 0) (his : i ≠ colVal s') : count (replaceColumn C t s') i = count C i := by sorry
