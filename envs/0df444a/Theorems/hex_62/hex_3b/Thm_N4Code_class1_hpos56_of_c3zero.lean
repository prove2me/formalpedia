-- Prove2me | Theorems.hex_62.hex_3b.Thm_N4Code_class1_hpos56_of_c3zero
-- name    : N4Code.class1_hpos56_of_c3zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:26:23.865963+00:00
-- url     : https://prove2.me/theorems/623b75af-bcf3-4ebb-8ae2-190136dae7b7
-- title:
--   N4 Code: class1 hpos56 of c3zero
-- statement:
--   With |3| = 0, |5| + |6| ≥ 2: parity forces both even, so
--   |5| = |6| = 0 would make rows 0 and 1 coincide.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3575-L3596
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3575-L3596

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.class1_hpos56_of_c3zero {n : ℕ} (C : Code n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (hpar53 : Even (count C 5) ↔ Even (count C 3))
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (h0 : count C 3 = 0) (hdist : DistinctRows C) :
    2 ≤ count C 5 + count C 6 := by sorry
