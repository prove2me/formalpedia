-- Prove2me | Theorems.hex_b4.hex_85.Thm_N4Code_count_swap36Code_five
-- name    : N4Code.count_swap36Code_five
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T20:58:31.6375+00:00
-- url     : https://prove2.me/theorems/b4858651-4ea8-47bf-91d3-1fe122228a8c
-- title:
--   N4 Code: count swap36 Code five
-- statement:
--   The 3↔6 swap fixes type-5 columns.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3416-L3421
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3416-L3421

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.count_swap36Code_five {n : ℕ} (C : Code n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6) :
    count (swap36Code C) 5 = count C 5 := by sorry
