-- Prove2me | Theorems.hex_da.hex_46.Thm_N4Code_alpha5_threshold_eq_W5Sum
-- name    : N4Code.alpha5_threshold_eq_W5Sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T20:19:18.516269+00:00
-- url     : https://prove2.me/theorems/da466516-85f1-5875-a72f-d656ed5fa6b8
-- title:
--   N4 Code: alpha5 threshold eq W5 Sum
-- statement:
--   Collapse the `w5` sum in the α⁵ threshold form to the 2D `W5Sum` (paper
--   `eq:115`): `w5` is uniquely `w5Arg`, and the remaining conditions are exactly
--   `W5mem`.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1576-L1625
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L1576-L1625

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.alpha5_threshold_eq_W5Sum {n : ℕ} (C : Code n) (d : ℕ) (hd : 1 ≤ d)
    (hpar35 : Even (count C 5) ↔ Even (count C 6))
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (htotal : totalCounts C {1, 3, 5, 6} = n) (h1 : count C 1 = 1)
    (h35 : count C 3 ≤ count C 5) :
    (∑ w3 ∈ Finset.Icc 0 (count C 3),
       ∑ w5 ∈ Finset.Icc 0 (count C 5),
         ∑ w6 ∈ Finset.Icc 0 (count C 6),
           if Y5WeightCond C w3 w5 w6 ∧ dRow3Less C w3 w5 w6 d then
             Nat.choose (count C 3) w3 * Nat.choose (count C 5) w5 *
               Nat.choose (count C 6) w6
           else 0)
    = W5Sum C d := by sorry
