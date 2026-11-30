-- Prove2me | Theorems.hex_bf.hex_25.Thm_N4Code_class3_of_cond2
-- name    : N4Code.class3_of_cond2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:15:26.517768+00:00
-- url     : https://prove2.me/theorems/bf25d0e5-c543-54c1-b00f-c1942e520d58
-- title:
--   N4 Code: class3 of cond2
-- statement:
--   `lm:all` (Lemma 15) Case-1 (ii): |1|=1, |5|=0, odd |3|,|6| force Class-III-b (paper
--   §III-D, Proof of Lemma 15, p. 148: "[ii)] |1|=1, |5|=0, |3| and |6| are odd.
--   Otherwise, C is Class-II-b").
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4428-L4438
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L4428-L4438

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.class3_of_cond2 {n : ℕ} (C : Code n)
    (htot : totalCounts C {1,3,5,6} = n)
    (h1 : count C 1 = 1) (h5 : count C 5 = 0)
    (h3o : Odd (count C 3)) (h6o : Odd (count C 6)) :
    ClassIII C := by sorry
