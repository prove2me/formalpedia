-- Prove2me | Theorems.hex_53.hex_a0.Thm_N4Code_dRow2_of_type1356
-- name    : N4Code.dRow2_of_type1356
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T19:41:56.159037+00:00
-- url     : https://prove2.me/theorems/53a03c3c-6cef-4f89-893d-f415045909da
-- title:
--   N4 Code: d Row2 of type1356
-- statement:
--   The N4 Code construction uses the d Row2 of type1356 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L318-L341
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L318-L341

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.dRow2_of_type1356 {n : ℕ} (C : Code n)
    (htypes : ∀ t : Fin n, colVal (C t) = 1 ∨ colVal (C t) = 3 ∨
      colVal (C t) = 5 ∨ colVal (C t) = 6) (y : Word n) :
    dRow C 2 y = w_i C 1 y + (count C 3 - w_i C 3 y) + w_i C 5 y +
      (count C 6 - w_i C 6 y) := by sorry
