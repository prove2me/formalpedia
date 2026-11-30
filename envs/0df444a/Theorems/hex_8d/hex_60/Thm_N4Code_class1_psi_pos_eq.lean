-- Prove2me | Theorems.hex_8d.hex_60.Thm_N4Code_class1_psi_pos_eq
-- name    : N4Code.class1_psi_pos_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:18:37.456106+00:00
-- url     : https://prove2.me/theorems/8d60aa7c-2795-51c3-9271-e5f6b1dd3d85
-- title:
--   N4 Code: class1 psi pos eq
-- statement:
--   `thm:11` (Theorem 16) |3| = |6| strictness: the branch-A word (zeros on type 3/5, ones
--   on type 6) lies in Y3 at distance |3|+1 and is not counted by the B-part, so
--   `Psi d > 0` for d ≥ |3|+1.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L2608-L2772
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L2608-L2772

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.class1_psi_pos_eq {n : ℕ} (C : Code n) (t : Fin n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (h1 : count C 1 = 1) (hcol : C t = col1)
    (hpar35 : Even (count C 5) ↔ Even (count C 6))
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (hpar53 : Even (count C 5) ↔ Even (count C 3))
    (h35 : count C 3 ≤ count C 5) (h36 : count C 3 ≤ count C 6)
    (htotal : totalCounts C {1, 3, 5, 6} = n)
    (hpos : 0 < count C 3) (heq : count C 3 = count C 6)
    (hd : count C 3 + 1 ≤ d) :
    Psi C t d > 0 := by sorry
