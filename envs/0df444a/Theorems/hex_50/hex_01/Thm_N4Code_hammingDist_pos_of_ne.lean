-- Prove2me | Theorems.hex_50.hex_01.Thm_N4Code_hammingDist_pos_of_ne
-- name    : N4Code.hammingDist_pos_of_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:15:03.548195+00:00
-- url     : https://prove2.me/theorems/50011a3a-64e0-48a2-89d0-cf80b64c1746
-- title:
--   N4 Code: hamming Dist pos of ne
-- statement:
--   The N4 Code construction uses the hamming Dist pos of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4081-L4083
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4081-L4083

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.hammingDist_pos_of_ne {n : ℕ} {x y : Word n} (h : x ≠ y) : 1 ≤ hammingDist x y := by sorry
