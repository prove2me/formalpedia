-- Prove2me | Theorems.hex_70.hex_8b.Thm_N4Code_one_bit_flip_1_to_5
-- name    : N4Code.one_bit_flip_1_to_5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:04:28.073467+00:00
-- url     : https://prove2.me/theorems/708b5b4f-9217-595f-9e36-e635c9b64e48
-- title:
--   N4 Code: one bit flip 1 to 5
-- statement:
--   The N4 Code construction uses the one bit flip 1 to 5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2260-L2297
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L2260-L2297

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.one_bit_flip_1_to_5 {n : ℕ} (C C' : Code n) (t : Fin n)
    (hcol : C t = col1) (hcol' : C' t = col5)
    (hsame : ∀ u : Fin n, u ≠ t → C' u = C u)
    (heven : Even (hammingDist (row1 C) (row3 C))) :
    UniversalBetter C' C := by sorry
