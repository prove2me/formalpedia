-- Prove2me | Theorems.hex_b1.hex_4e.Thm_N4Code_class1_psi_pos
-- name    : N4Code.class1_psi_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:06:47.996142+00:00
-- url     : https://prove2.me/theorems/b14ebaf6-ee39-4d12-973c-fe7928d3bc76
-- title:
--   N4 Code: class1 psi pos
-- statement:
--   For the Class-I `|1|=1`, `|3|=min>0`, `|3|<|6|` case, `Psi n > 0` at the
--   top distance `d = n`, by strict domination plus the witness.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L2568-L2603
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L2568-L2603

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.class1_psi_pos {n : ℕ} (C : Code n) (t : Fin n)
    (hn : 1 ≤ n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (h1 : count C 1 = 1) (hcol : C t = col1)
    (hpar35 : Even (count C 5) ↔ Even (count C 6))
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (hpar53 : Even (count C 5) ↔ Even (count C 3))
    (h35 : count C 3 ≤ count C 5) (h36 : count C 3 ≤ count C 6)
    (htotal : totalCounts C {1, 3, 5, 6} = n)
    (hpos : 0 < count C 3) (hlt : count C 3 < count C 6)
    (h6 : 2 ≤ count C 6) :
    Psi C t n > 0 := by sorry
