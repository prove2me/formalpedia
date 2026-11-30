-- Prove2me | Theorems.hex_63.hex_44.Thm_N4Code_class1_one_col5_strict
-- name    : N4Code.class1_one_col5_strict
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:13:47.867843+00:00
-- url     : https://prove2.me/theorems/6344f897-cc40-5924-b219-83131b716d6c
-- title:
--   N4 Code: class1 one col5 strict
-- statement:
--   `thm:11` (Theorem 16) argmin = col5 reduction: when |5| is the strict minimizer, the
--   `swap12` equivalence (types 3↔5) reduces the comparison to the |3| = min
--   case.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3119-L3223
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3119-L3223

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.class1_one_col5_strict {n : ℕ} (C : Code n) (t : Fin n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (h1 : count C 1 = 1) (hcol : C t = col1)
    (hpar35 : Even (count C 5) ↔ Even (count C 6))
    (_hpar36 : Even (count C 3) ↔ Even (count C 6))
    (hpar53 : Even (count C 5) ↔ Even (count C 3))
    (htotal : totalCounts C {1, 3, 5, 6} = n)
    (h5min : ¬ (count C 3 ≤ count C 5 ∧ count C 3 ≤ count C 6))
    (h56 : count C 5 ≤ count C 6) (hpos56 : 2 ≤ count C 5 + count C 6) :
    UniversalStrictBetter (replaceColumn C t col5) C := by sorry
