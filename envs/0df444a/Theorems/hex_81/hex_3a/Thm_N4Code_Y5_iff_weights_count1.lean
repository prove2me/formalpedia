-- Prove2me | Theorems.hex_81.hex_3a.Thm_N4Code_Y5_iff_weights_count1
-- name    : N4Code.Y5_iff_weights_count1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:27:38.720461+00:00
-- url     : https://prove2.me/theorems/813ac177-0409-5668-a29e-a7d9dc026b1b
-- title:
--   N4 Code: Y5 iff weights count1
-- statement:
--   The N4 Code construction uses the Y5 iff weights count1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L456-L502
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L456-L502

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.Y5_iff_weights_count1 {n : ℕ} (C : Code n) (t : Fin n) (y : Word n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (h1 : count C 1 = 1) (hcol : C t = col1) :
    Y5 C t y ↔ y t = true ∧
      count C 6 + 2 * w_i C 5 y = count C 5 + 2 * w_i C 6 y ∧
      count C 3 + count C 5 + 1 ≤ 2 * (w_i C 3 y + w_i C 5 y) ∧
      count C 3 + 2 * w_i C 6 y + 1 ≤ 2 * w_i C 3 y + count C 6 := by sorry
