-- Prove2me | Theorems.hex_8d.hex_f7.Thm_N4Code_Y3B_word_c3one_low
-- name    : N4Code.Y3B_word_c3one_low
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:43:24.385263+00:00
-- url     : https://prove2.me/theorems/8df708c3-4f99-4524-9ba3-d0be9a1d0eee
-- title:
--   N4 Code: Y3 B word c3one low
-- statement:
--   A word with y_t = 1, w3 = 0, 2w5+1 = |5|, 2w6 ≥ |6|+1 and
--   2w1+|6| ≤ 2w6+|1|+1 is a Y3 word of the B-branch with dCode ≤ n/2+1
--   (paper eq. 3yd1–3yd4; eq. sa_6).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L6080-L6150
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L6080-L6150

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.Y3B_word_c3one_low {n : ℕ} (C : Code n) (t : Fin n) (y : Word n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (hcol : C t = col1) (h3 : count C 3 = 1)
    (htotal : totalCounts C {1, 3, 5, 6} = n)
    (hyt : y t = true)
    (hw3 : w_i C 3 y = 0)
    (hw1pos : 1 ≤ w_i C 1 y)
    (hw5 : 2 * w_i C 5 y + 1 = count C 5)
    (hw6ge : count C 6 + 1 ≤ 2 * w_i C 6 y)
    (hw16 : 2 * w_i C 1 y + count C 6 ≤ 2 * w_i C 6 y + count C 1 + 1) :
    Y3 C t y ∧ 1 ≤ dCode C y ∧ dCode C y ≤ n / 2 + 1 := by sorry
