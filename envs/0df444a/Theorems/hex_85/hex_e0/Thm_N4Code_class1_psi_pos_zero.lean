-- Prove2me | Theorems.hex_85.hex_e0.Thm_N4Code_class1_psi_pos_zero
-- name    : N4Code.class1_psi_pos_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:08:41.558046+00:00
-- url     : https://prove2.me/theorems/85e00a22-f3cf-486f-af33-99b21635d8ed
-- title:
--   N4 Code: class1 psi pos zero
-- statement:
--   `thm:11` (Theorem 16) |3| = 0 strictness: with |3| = 0 the W5 set is empty, so
--   `Σα⁵ = 0`, while the Y3 weight-sum is positive at `d = n` (a branch-A or
--   branch-B word exists); hence `Psi n > 0`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L2827-L2997
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L2827-L2997

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.class1_psi_pos_zero {n : ℕ} (C : Code n) (t : Fin n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (h1 : count C 1 = 1) (hcol : C t = col1)
    (hpar35 : Even (count C 5) ↔ Even (count C 6))
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (hpar53 : Even (count C 5) ↔ Even (count C 3))
    (h35 : count C 3 ≤ count C 5) (h36 : count C 3 ≤ count C 6)
    (htotal : totalCounts C {1, 3, 5, 6} = n)
    (h0 : count C 3 = 0) (hpos56 : 2 ≤ count C 5 + count C 6) :
    Psi C t n > 0 := by sorry
