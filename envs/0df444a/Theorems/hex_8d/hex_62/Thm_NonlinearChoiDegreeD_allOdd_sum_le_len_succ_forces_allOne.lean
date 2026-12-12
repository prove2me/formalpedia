-- Prove2me | Theorems.hex_8d.hex_62.Thm_NonlinearChoiDegreeD_allOdd_sum_le_len_succ_forces_allOne
-- name    : NonlinearChoiDegreeD.allOdd_sum_le_len_succ_forces_allOne
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:14:25.354893+00:00
-- url     : https://prove2.me/theorems/8d626f88-dab7-5c96-a29a-134ccff225d1
-- title:
--   All Odd sum le len succ forces all One: Helper: if every entry in `xs` is odd and `sumNat xs <= xs.length + 1`, then every entry equals 1
-- statement:
--   Helper: if every entry in `xs` is odd and `sumNat xs <= xs.length + 1`, then every entry equals 1.
--       This is the exact combinatorial heart of Theorem 2.1: any entry >= 3 forces the sum to be >= len + 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonlinearChoiDegreeD.allOdd_sum_le_len_succ_forces_allOne` from `src/lean/NonlinearChoiDegreeD.lean` (`ARR-2026-1S5Q3AY1B588JV9H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Degree-d Nonlinear Choi-Jamiolkowski Equivalence, Sharp k-Positivity Staircases, and Cubic Schur-Weyl Thresholds", AIRR.SCIENCE record ARR-2026-1S5Q3AY1B588JV9H, https://airr.science/papers/ARR-2026-1S5Q3AY1B588JV9H/ — src/lean/NonlinearChoiDegreeD.lean#L42-L54

import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD

theorem NonlinearChoiDegreeD.allOdd_sum_le_len_succ_forces_allOne (xs : List Nat)
    (hodd : allOdd xs) (hsum : sumNat xs ≤ xs.length + 1) : allOne xs := by sorry
