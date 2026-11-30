-- Prove2me | Theorems.hex_66.hex_68.Thm_N4Code_class1_alpha5_eq_zero_c3one
-- name    : N4Code.class1_alpha5_eq_zero_c3one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:44:27.48988+00:00
-- url     : https://prove2.me/theorems/6668bacc-8e53-489b-a171-29fae73d0acd
-- title:
--   N4 Code: class1 alpha5 eq zero c3one
-- statement:
--   With |3| = 1, α⁵(d) = 0 unless d ∈ {n/2−1, n/2} (paper eq. 5yc1).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L4904-L4923
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L4904-L4923

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.class1_alpha5_eq_zero_c3one {n : ℕ} (C : Code n) (t : Fin n) (d : ℕ)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (hcol : C t = col1) (h3 : count C 3 = 1)
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (hpar53 : Even (count C 5) ↔ Even (count C 3))
    (htotal : totalCounts C {1, 3, 5, 6} = n)
    (hd : d ≠ n / 2 - 1 ∧ d ≠ n / 2) :
    alpha5 C t d = 0 := by sorry
