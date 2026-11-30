-- Prove2me | Theorems.hex_59.hex_4d.Thm_N4Code_lm_columns17_total
-- name    : N4Code.lm_columns17_total
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:10.919882+00:00
-- url     : https://prove2.me/theorems/594d94da-b41a-49df-a5fe-9d54e5e179a9
-- title:
--   N4 Code: lm columns17 total
-- statement:
--   The n columns of a {1..7}-code sum to n over types 1..7.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4706-L4718
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4706-L4718

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.lm_columns17_total (C : Code n)
    (hcols : ∀ t : Fin n, 1 ≤ colVal (C t) ∧ colVal (C t) ≤ 7) :
    totalCounts C ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) = n := by sorry
