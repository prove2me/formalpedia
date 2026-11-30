-- Prove2me | Theorems.hex_99.hex_3f.Thm_N4Code_Y3B_word_c3zero
-- name    : N4Code.Y3B_word_c3zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:37:08.477275+00:00
-- url     : https://prove2.me/theorems/993fc266-1075-5fd6-a99e-2cee1f0435c8
-- title:
--   N4 Code: Y3 B word c3zero
-- statement:
--   A word with y_t = 1, 2w5 = |5|, 2w6 ≥ |6| and 2w1+|6| ≤ 2w6+|1| is a
--   Y3 word of the (weak) B-branch with dCode ≤ (n+1)/2 (paper eq. 3yd1–3yd4,
--   eq. a3xs; the dCode condition is automatic).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L4403-L4497
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L4403-L4497

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.Y3B_word_c3zero {n : ℕ} (C : Code n) (t : Fin n) (y : Word n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (hcol : C t = col1) (h3 : count C 3 = 0)
    (hpar53 : Even (count C 5) ↔ Even (count C 3))
    (htotal : totalCounts C {1, 3, 5, 6} = n)
    (hyt : y t = true)
    (hw1pos : 1 ≤ w_i C 1 y)
    (hw5 : 2 * w_i C 5 y = count C 5)
    (hw6ge : count C 6 ≤ 2 * w_i C 6 y)
    (hw16 : 2 * w_i C 1 y + count C 6 ≤ 2 * w_i C 6 y + count C 1) :
    Y3 C t y ∧ 1 ≤ dCode C y ∧ dCode C y ≤ (n + 1) / 2 := by sorry
