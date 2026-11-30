-- Prove2me | Theorems.hex_a8.hex_c2.Thm_N4Code_Y5WeightCond_dRow3Less_iff
-- name    : N4Code.Y5WeightCond_dRow3Less_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:58:09.6605+00:00
-- url     : https://prove2.me/theorems/a8c242b9-cef0-4cd4-9686-f29946217d41
-- title:
--   N4 Code: Y5 Weight Cond d Row3 Less iff
-- statement:
--   The `Y5WeightCond ∧ dRow3 < d` condition at a fixed `(w3,w6)` is equivalent
--   to `w5 = w5Arg` together with the 2D `W5mem` condition (paper `eq:5yc1`–
--   `eq:5yc5` and `eq:115`, with the threshold from the Class-I blocklength
--   identity).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1478-L1571
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1478-L1571

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.Y5WeightCond_dRow3Less_iff {n : ℕ} (C : Code n) (d w3 w5 w6 : ℕ)
    (hd : 1 ≤ d) (hpar35 : Even (count C 5) ↔ Even (count C 6))
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (htotal : totalCounts C {1, 3, 5, 6} = n) (h1 : count C 1 = 1)
    (h35 : count C 3 ≤ count C 5) (hw3 : w3 ≤ count C 3) (hw5 : w5 ≤ count C 5)
    (hw6 : w6 ≤ count C 6) :
    (Y5WeightCond C w3 w5 w6 ∧ dRow3Less C w3 w5 w6 d) ↔
      (w5 = w5Arg C w6 ∧ W5mem C d w3 w6) := by sorry
