-- Prove2me | Theorems.hex_91.hex_18.Thm_N4Code_count_swap36Code_one
-- name    : N4Code.count_swap36Code_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:01:34.300492+00:00
-- url     : https://prove2.me/theorems/9118fa5b-e637-4876-a858-dada74d805fc
-- title:
--   N4 Code: count swap36 Code one
-- statement:
--   The 3↔6 swap fixes type-1 columns.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3400-L3405
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3400-L3405

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.count_swap36Code_one {n : ℕ} (C : Code n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6) :
    count (swap36Code C) 1 = count C 1 := by sorry
