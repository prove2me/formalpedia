-- Prove2me | Theorems.hex_b6.hex_75.Thm_N4Code_class2_to_class1
-- name    : N4Code.class2_to_class1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:24:12.944874+00:00
-- url     : https://prove2.me/theorems/b6753f3d-d916-44af-9a0b-2ba3ef4f2af1
-- title:
--   N4 Code: class2 to class1
-- statement:
--   Lemma `thm:class2` (Lemma 14) (1): a Class-II code is equal to some Class-I code with
--   |1| one smaller.  (Change a type-1 column to type 3; the two w-parities of
--   condition (i) of `thm:even` (Theorem 8) hold for both Class-II subclasses.)
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2043-L2137
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2043-L2137

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.class2_to_class1 {n : ℕ} (C : Code n) (h : ClassII C) :
    ∃ C' : Code n, ClassI C' ∧ UniversalEqual C' C ∧ count C' 1 = count C 1 - 1 := by sorry
