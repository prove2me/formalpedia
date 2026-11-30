-- Prove2me | Theorems.hex_cf.hex_28.Thm_N4Code_colVal_swap12Code
-- name    : N4Code.colVal_swap12Code
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T19:58:38.72548+00:00
-- url     : https://prove2.me/theorems/cf282d58-aedf-4400-ac09-e802b37b3574
-- title:
--   N4 Code: col Val swap12 Code
-- statement:
--   `colVal` of the 3↔5-swapped column.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L946-L958
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L946-L958

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.colVal_swap12Code {n : ℕ} (C : Code n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6) (u : Fin n) :
    colVal (swap12Code C u) = swapVal12 (colVal (C u)) := by sorry
