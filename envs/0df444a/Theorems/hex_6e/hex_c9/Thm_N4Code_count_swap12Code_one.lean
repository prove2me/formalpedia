-- Prove2me | Theorems.hex_6e.hex_c9.Thm_N4Code_count_swap12Code_one
-- name    : N4Code.count_swap12Code_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T20:19:12.296648+00:00
-- url     : https://prove2.me/theorems/6ec92d66-7c9b-4e0c-92a7-68aba7a914d1
-- title:
--   N4 Code: count swap12 Code one
-- statement:
--   `swap12` fixes type-1 columns.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L969-L974
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L969-L974

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.count_swap12Code_one {n : ℕ} (C : Code n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6) :
    count (swap12Code C) 1 = count C 1 := by sorry
