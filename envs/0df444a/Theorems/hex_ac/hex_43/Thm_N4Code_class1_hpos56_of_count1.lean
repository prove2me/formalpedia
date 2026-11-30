-- Prove2me | Theorems.hex_ac.hex_43.Thm_N4Code_class1_hpos56_of_count1
-- name    : N4Code.class1_hpos56_of_count1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:25:47.782576+00:00
-- url     : https://prove2.me/theorems/ac4368db-194d-5aa3-9346-a6605fcb5572
-- title:
--   N4 Code: class1 hpos56 of count1
-- statement:
--   In a genuine code with |5| ≤ |6|, |5| + |6| ≥ 2: parity makes the pair
--   (0,1) impossible, and `DistinctRows` excludes |5| = |6| = 0 (rows 0 and 1
--   would coincide).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3555-L3571
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3555-L3571

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.class1_hpos56_of_count1 {n : ℕ} (C : Code n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (hpar35 : Even (count C 5) ↔ Even (count C 6))
    (h56 : count C 5 ≤ count C 6) (hdist : DistinctRows C) :
    2 ≤ count C 5 + count C 6 := by sorry
