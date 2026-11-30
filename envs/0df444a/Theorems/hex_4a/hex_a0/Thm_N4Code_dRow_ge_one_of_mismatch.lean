-- Prove2me | Theorems.hex_4a.hex_a0.Thm_N4Code_dRow_ge_one_of_mismatch
-- name    : N4Code.dRow_ge_one_of_mismatch
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:01:05.764779+00:00
-- url     : https://prove2.me/theorems/4aa0b6ab-93c7-5540-b610-749fc08832fb
-- title:
--   N4 Code: d Row ge one of mismatch
-- statement:
--   A row distance is at least one when y disagrees with the row at one position.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L162-L173
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L162-L173

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.dRow_ge_one_of_mismatch {n : ℕ} (C : Code n) (j : Fin 4) (t : Fin n) (y : Word n)
    (h : y t ≠ row C j t) : 1 ≤ dRow C j y := by sorry
