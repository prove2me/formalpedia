-- Prove2me | Theorems.hex_aa.hex_16.Thm_N4Code_one_bit_flip_2_to_6
-- name    : N4Code.one_bit_flip_2_to_6
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:11:43.081111+00:00
-- url     : https://prove2.me/theorems/aa164b68-76cc-4bd1-aafa-fa0b03ceaba5
-- title:
--   N4 Code: one bit flip 2 to 6
-- statement:
--   The N4 Code construction uses the one bit flip 2 to 6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2302-L2339
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2302-L2339

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.one_bit_flip_2_to_6 {n : ℕ} (C C' : Code n) (t : Fin n)
    (hcol : C t = colOfNat 2) (hcol' : C' t = col6)
    (hsame : ∀ u : Fin n, u ≠ t → C' u = C u)
    (heven : Even (hammingDist (row1 C) (row2 C))) :
    UniversalBetter C' C := by sorry
