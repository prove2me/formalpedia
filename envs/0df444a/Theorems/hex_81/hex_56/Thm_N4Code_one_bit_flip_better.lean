-- Prove2me | Theorems.hex_81.hex_56.Thm_N4Code_one_bit_flip_better
-- name    : N4Code.one_bit_flip_better
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:58:39.728903+00:00
-- url     : https://prove2.me/theorems/81563b68-3694-5cc7-a71e-cb2702a42096
-- title:
--   N4 Code: one bit flip better
-- statement:
--   `thm:even` (Theorem 8) comparison part: replacing a type-1 column by type 3 is never
--   worse when w(c₃⊕c₄) is even.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L712-L718
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L712-L718

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.one_bit_flip_better {n : ℕ} (C C' : Code n) (t : Fin n)
    (hcol : C t = col1) (hcol' : C' t = col3)
    (hsame : ∀ u : Fin n, u ≠ t → C' u = C u)
    (heven : Even (hammingDist (row2 C) (row3 C))) :
    UniversalBetter C' C := by sorry
