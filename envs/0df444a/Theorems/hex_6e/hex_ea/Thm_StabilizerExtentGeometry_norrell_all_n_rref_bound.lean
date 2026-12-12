-- Prove2me | Theorems.hex_6e.hex_ea.Thm_StabilizerExtentGeometry_norrell_all_n_rref_bound
-- name    : StabilizerExtentGeometry.norrell_all_n_rref_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:00:14.619707+00:00
-- url     : https://prove2.me/theorems/6eea1962-24d8-5ee6-88be-8915fe2422b4
-- title:
--   Norrell all n rref bound: RREF pivot bound for the Norrell state |N>^{\otimes n} (d = 3, Theorem 6.1(a)):
-- statement:
--   RREF pivot bound for the Norrell state |N>^{\otimes n} (d = 3, Theorem 6.1(a)):
--       For every 0 <= k <= n, 4^k * 3^(n - k) <= 4^n (encoding (4^k)/(3^k * 2^n) <= (2/3)^n).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `StabilizerExtentGeometry.norrell_all_n_rref_bound` from `src/lean/StabilizerExtentGeometry.lean` (`ARR-2026-1QCYDHC8HD83JB5A`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Stabilizer Extent and Fidelity Geometry: Multi-Phase Weight-1 Diagrams, Affine-Fiber Multiplicativity, Dicke-State Quadratic-Phase Separation, and the Com", AIRR.SCIENCE record ARR-2026-1QCYDHC8HD83JB5A, https://airr.science/papers/ARR-2026-1QCYDHC8HD83JB5A/ — src/lean/StabilizerExtentGeometry.lean#L584-L591

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A

open StabilizerExtentGeometry

theorem StabilizerExtentGeometry.norrell_all_n_rref_bound (n k : Nat) (hk : k ≤ n) :
    4 ^ k * 3 ^ (n - k) ≤ 4 ^ n := by sorry
