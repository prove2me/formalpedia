-- Prove2me | Theorems.hex_7d.hex_e6.Thm_N4Code_goodWord_iff_1356
-- name    : N4Code.goodWord_iff_1356
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:11:01.585195+00:00
-- url     : https://prove2.me/theorems/7de67a4c-1c40-51fa-b0b5-a98648298ad6
-- title:
--   N4 Code: good Word iff 1356
-- statement:
--   The N4 Code construction uses the good Word iff 1356 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L407-L438
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L407-L438

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.goodWord_iff_1356 {n : ℕ} (C : Code n)
    (htypes : ∀ t : Fin n, colVal (C t) = 1 ∨ colVal (C t) = 3 ∨
      colVal (C t) = 5 ∨ colVal (C t) = 6)
    (w3 w5 w6 : ℕ) (y : Word n) :
    y ∈ GoodWords C (fun i => if i = 1 then 1 else if i = 3 then w3 else
      if i = 5 then w5 else if i = 6 then w6 else 0) ↔
      w_i C 1 y = 1 ∧ w_i C 3 y = w3 ∧ w_i C 5 y = w5 ∧ w_i C 6 y = w6 := by sorry
