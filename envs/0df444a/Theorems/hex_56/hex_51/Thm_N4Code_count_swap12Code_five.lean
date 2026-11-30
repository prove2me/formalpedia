-- Prove2me | Theorems.hex_56.hex_51.Thm_N4Code_count_swap12Code_five
-- name    : N4Code.count_swap12Code_five
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T20:19:19.707349+00:00
-- url     : https://prove2.me/theorems/5651aea2-b2b2-4fbe-ba4c-b39122b9ee99
-- title:
--   N4 Code: count swap12 Code five
-- statement:
--   `swap12` sends type-3 columns to type-5 columns.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L977-L982
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L977-L982

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.count_swap12Code_five {n : ℕ} (C : Code n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6) :
    count (swap12Code C) 5 = count C 3 := by sorry
