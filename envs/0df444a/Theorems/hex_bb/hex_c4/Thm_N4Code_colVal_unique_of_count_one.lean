-- Prove2me | Theorems.hex_bb.hex_c4.Thm_N4Code_colVal_unique_of_count_one
-- name    : N4Code.colVal_unique_of_count_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T20:37:11.996107+00:00
-- url     : https://prove2.me/theorems/bbc42d66-b7ce-4807-8ab0-b3c8f86a616f
-- title:
--   N4 Code: col Val unique of count one
-- statement:
--   A column of type i is unique when |i| = 1.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L321-L346
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/FiniteN.lean#L321-L346

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.colVal_unique_of_count_one {n : ℕ} {C : Code n} {i : ℕ} (t0 : Fin n)
    (ht0 : colVal (C t0) = i) (h1 : count C i = 1) :
    ∀ u : Fin n, colVal (C u) = i → u = t0 := by sorry
