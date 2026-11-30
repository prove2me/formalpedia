-- Prove2me | Theorems.hex_9e.hex_df.Thm_N4Code_class2_of_w24_even_odd_w03_w13
-- name    : N4Code.class2_of_w24_even_odd_w03_w13
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:15:21.656428+00:00
-- url     : https://prove2.me/theorems/9edf6992-d4ea-564c-8b99-536f02a24c14
-- title:
--   N4 Code: class2 of w24 even odd w03 w13
-- statement:
--   `lm:all` (Lemma 15) Case-1 (i): odd w(c₁⊕c₃) and w(c₂⊕c₃) with even w(c₃⊕c₄) force
--   Class-II (paper §III-D, Proof of Lemma 15, p. 148: "[i)] w(c₁⊕c₃) and
--   w(c₂⊕c₃) are odd.  Otherwise, C is Class-II").
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4406-L4423
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4406-L4423

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.class2_of_w24_even_odd_w03_w13 {n : ℕ} (C : Code n)
    (htot : totalCounts C {1,3,5,6} = n) (h1pos : 0 < count C 1)
    (h03 : Odd (hammingDist (row0 C) (row2 C)))
    (h13 : Odd (hammingDist (row1 C) (row2 C)))
    (h24 : Even (hammingDist (row2 C) (row3 C))) :
    ClassII C := by sorry
