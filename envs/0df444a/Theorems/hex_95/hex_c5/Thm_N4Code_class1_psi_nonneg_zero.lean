-- Prove2me | Theorems.hex_95.hex_c5.Thm_N4Code_class1_psi_nonneg_zero
-- name    : N4Code.class1_psi_nonneg_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:08:00.925276+00:00
-- url     : https://prove2.me/theorems/95c55306-24e1-5b83-8eff-ff05ee1bfc4d
-- title:
--   N4 Code: class1 psi nonneg zero
-- statement:
--   `thm:11` (Theorem 16) |3| = 0 case: `Psi d ≥ 0` for all d (with |3| = 0, `Σα⁵ = 0`).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L2805-L2822
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L2805-L2822

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.class1_psi_nonneg_zero {n : ℕ} (C : Code n) (t : Fin n) (d : ℕ) (hd : 1 ≤ d)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (h1 : count C 1 = 1) (hcol : C t = col1)
    (hpar35 : Even (count C 5) ↔ Even (count C 6))
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (hpar53 : Even (count C 5) ↔ Even (count C 3))
    (h35 : count C 3 ≤ count C 5) (h36 : count C 3 ≤ count C 6)
    (htotal : totalCounts C {1, 3, 5, 6} = n) (h0 : count C 3 = 0) :
    Psi C t d ≥ 0 := by sorry
