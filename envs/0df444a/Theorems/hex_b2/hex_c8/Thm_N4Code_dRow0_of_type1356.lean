-- Prove2me | Theorems.hex_b2.hex_c8.Thm_N4Code_dRow0_of_type1356
-- name    : N4Code.dRow0_of_type1356
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T19:42:03.619719+00:00
-- url     : https://prove2.me/theorems/b2c82e42-b929-4a0a-b656-bafb789fdac2
-- title:
--   N4 Code: d Row0 of type1356
-- statement:
--   The N4 Code construction uses the d Row0 of type1356 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L260-L285
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L260-L285

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.dRow0_of_type1356 {n : ℕ} (C : Code n)
    (htypes : ∀ t : Fin n, colVal (C t) = 1 ∨ colVal (C t) = 3 ∨
      colVal (C t) = 5 ∨ colVal (C t) = 6) (y : Word n) :
    dRow C 0 y = w_i C 1 y + w_i C 3 y + w_i C 5 y + w_i C 6 y := by sorry
