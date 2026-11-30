-- Prove2me | Theorems.hex_c8.hex_8a.Thm_N4Code_lm_all
-- name    : N4Code.lm_all
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:33:29.927867+00:00
-- url     : https://prove2.me/theorems/c88a6641-9328-4f66-8ede-604212fb0d0c
-- title:
--   N4 Code: lm all
-- statement:
--   Lemma `lm:all` (Lemma 15): optimal codes with columns only in types 1..14 are
--   equivalent to linear, Class-I, Class-II, or Class-III codes (paper §III-D,
--   p. 148).  (`2 ≤ n` is the
--   paper's blocklength standing assumption; for `n = 0,1` no linear/Class-I/II/III
--   code exists and the statement is false.  The `thm:even` (Theorem 8) Case-1 condition (iii)
--   is handled by the `swapRows01Code` equivalence to Class-III-b, see Notation.md
--   §4.11.)
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L5566-L5668
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L5566-L5668

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.lm_all (n : ℕ) (hn : 2 ≤ n) (C : Code n)
    (hcols : ∀ t : Fin n, 1 ≤ colVal (C t) ∧ colVal (C t) ≤ 14)
    (hnoStrict : ∀ D : Code n, UniversalStrictBetter D C → False) :
    ∃ C' : Code n, Equivalent C C' ∧
      (IsLinear C' ∨ ClassI C' ∨ ClassII C' ∨ ClassIII C') := by sorry
