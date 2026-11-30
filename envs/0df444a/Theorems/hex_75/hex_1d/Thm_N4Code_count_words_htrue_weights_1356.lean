-- Prove2me | Theorems.hex_75.hex_1d.Thm_N4Code_count_words_htrue_weights_1356
-- name    : N4Code.count_words_htrue_weights_1356
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:29:13.70847+00:00
-- url     : https://prove2.me/theorems/751d2734-4ea9-5e36-8aba-d3ca01908225
-- title:
--   N4 Code: count words htrue weights 1356
-- statement:
--   Number of words with y_t = 1 and prescribed weights (w1, w5, w6) on the
--   types 1, 5, 6 of a |3| = 0 code: C(|1|−1,w1−1)·C(|5|,w5)·C(|6|,w6) (paper §3.1
--   counting, with the type-1 column t forced to be one).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3820-L4063
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3820-L4063

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.count_words_htrue_weights_1356 {n : ℕ} (C : Code n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (h3 : count C 3 = 0) (t : Fin n) (hcol : C t = col1) (w1 w5 w6 : ℕ)
    (hw1pos : 1 ≤ w1) :
    ((Finset.univ : Finset (Word n)).filter
      fun y => y t = true ∧ w_i C 1 y = w1 ∧ w_i C 5 y = w5 ∧ w_i C 6 y = w6).card =
      Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 5) w5 *
        Nat.choose (count C 6) w6 := by sorry
