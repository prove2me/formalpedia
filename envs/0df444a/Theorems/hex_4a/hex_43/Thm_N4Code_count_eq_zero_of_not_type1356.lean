-- Prove2me | Theorems.hex_4a.hex_43.Thm_N4Code_count_eq_zero_of_not_type1356
-- name    : N4Code.count_eq_zero_of_not_type1356
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T19:56:51.808087+00:00
-- url     : https://prove2.me/theorems/4a43d807-240d-4ca2-a732-1f640cfd9a70
-- title:
--   N4 Code: count eq zero of not type1356
-- statement:
--   A column type outside `{1,3,5,6}` has count zero when all columns are in
--   that set.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L241-L255
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L241-L255

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.count_eq_zero_of_not_type1356 {n : ℕ} (C : Code n)
    (htypes : ∀ t : Fin n, colVal (C t) = 1 ∨ colVal (C t) = 3 ∨
      colVal (C t) = 5 ∨ colVal (C t) = 6) {i : ℕ}
    (h1 : i ≠ 1) (h3 : i ≠ 3) (h5 : i ≠ 5) (h6 : i ≠ 6) :
    count C i = 0 := by sorry
