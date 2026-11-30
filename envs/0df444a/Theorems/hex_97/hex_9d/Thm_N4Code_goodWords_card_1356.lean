-- Prove2me | Theorems.hex_97.hex_9d.Thm_N4Code_goodWords_card_1356
-- name    : N4Code.goodWords_card_1356
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:37:35.259385+00:00
-- url     : https://prove2.me/theorems/979df89e-7ab7-457f-b5da-48ccf22fdc78
-- title:
--   N4 Code: good Words card 1356
-- statement:
--   The N4 Code construction uses the good Words card 1356 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L376-L401
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L376-L401

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.goodWords_card_1356 {n : ℕ} (C : Code n)
    (htypes : ∀ t : Fin n, colVal (C t) = 1 ∨ colVal (C t) = 3 ∨
      colVal (C t) = 5 ∨ colVal (C t) = 6)
    (h1 : count C 1 = 1) (k3 k5 k6 : ℕ) :
    (GoodWords C (fun i => if i = 1 then 1 else if i = 3 then k3 else
      if i = 5 then k5 else if i = 6 then k6 else 0)).card =
      Nat.choose (count C 3) k3 * Nat.choose (count C 5) k5 * Nat.choose (count C 6) k6 := by sorry
