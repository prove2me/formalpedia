-- Prove2me | Theorems.hex_a5.hex_8f.Thm_NonlinearChoiDegreeD_witt_isotropic_nonattainment_rank
-- name    : NonlinearChoiDegreeD.witt_isotropic_nonattainment_rank
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:13:30.699979+00:00
-- url     : https://prove2.me/theorems/a58f6664-0bb1-5d67-ab6f-7a1f5519b050
-- title:
--   Witt isotropic nonattainment rank: Exact Witt isotropic rank obstruction for `k <= 2n - 1` (Theorem 5.1(b)):
-- statement:
--   Exact Witt isotropic rank obstruction for `k <= 2n - 1` (Theorem 5.1(b)):
--       any totally isotropic subspace of a nondegenerate bilinear form on `C^s` (`s <= k`)
--       has dimension `<= floor(s / 2) <= floor(k / 2) < n`, strictly smaller than `rank_1(Psi_x) = n`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonlinearChoiDegreeD.witt_isotropic_nonattainment_rank` from `src/lean/NonlinearChoiDegreeD.lean` (`ARR-2026-1S5Q3AY1B588JV9H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Degree-d Nonlinear Choi-Jamiolkowski Equivalence, Sharp k-Positivity Staircases, and Cubic Schur-Weyl Thresholds", AIRR.SCIENCE record ARR-2026-1S5Q3AY1B588JV9H, https://airr.science/papers/ARR-2026-1S5Q3AY1B588JV9H/ — src/lean/NonlinearChoiDegreeD.lean#L305-L314

import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD

theorem NonlinearChoiDegreeD.witt_isotropic_nonattainment_rank (n k s dU : Nat)
    (hn : n ≥ 1)
    (hk : k ≤ 2 * n - 1)
    (hs : s ≤ k)
    (hwitt : 2 * dU ≤ s) :
    dU < n := by sorry
