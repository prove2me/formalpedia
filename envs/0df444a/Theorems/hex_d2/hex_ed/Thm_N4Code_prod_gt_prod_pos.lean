-- Prove2me | Theorems.hex_d2.hex_ed.Thm_N4Code_prod_gt_prod_pos
-- name    : N4Code.prod_gt_prod_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:19:32.209728+00:00
-- url     : https://prove2.me/theorems/d2ed0be6-a2cd-5686-9053-2411b58b12f7
-- title:
--   N4 Code: prod gt prod pos
-- statement:
--   The N4 Code construction uses the prod gt prod pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5024-L5049
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L5024-L5049

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000

theorem N4Code.prod_gt_prod_pos (n : ℕ) (r1 r2 : ℕ → ℚ) (hn : 0 < n)
    (h : ∀ j, j < n → 0 < r2 j ∧ r2 j < r1 j) :
    (∏ j ∈ Finset.range n, r1 j) > (∏ j ∈ Finset.range n, r2 j) := by sorry
