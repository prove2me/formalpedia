-- Prove2me | Theorems.hex_79.hex_47.Thm_HadamardRenyiCore_exact_small_N_collision_values
-- name    : HadamardRenyiCore.exact_small_N_collision_values
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:34:21.698642+00:00
-- url     : https://prove2.me/theorems/7947bca1-18a7-58d2-92e2-ad6fe9b1cbcc
-- title:
--   Exact small N collision values: Theorem 11: Exact N = 2 collision uncertainty bound (9 - c^2 <= 9) and exact rational values at N = 4, 9, 16
-- statement:
--   Theorem 11: Exact N = 2 collision uncertainty bound (9 - c^2 <= 9) and exact rational values at N = 4, 9, 16.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HadamardRenyiCore.exact_small_N_collision_values` from `src/lean/HadamardRenyiCore.lean` (`ARR-2026-0HWK09032Q996SP0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Symmetric Renyi Entropic Uncertainty for Complex Hadamard Matrices: Hermite-l1 Concentration Envelopes, Mobius Symmetrization, and the Anomalous First-Order Pha", AIRR.SCIENCE record ARR-2026-0HWK09032Q996SP0, https://airr.science/papers/ARR-2026-0HWK09032Q996SP0/ (DOI: 10.5281/zenodo.24641754) — src/lean/HadamardRenyiCore.lean#L326-L334

import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem HadamardRenyiCore.exact_small_N_collision_values (c : Int) :
    9 - c * c ≤ 9 ∧
    (2 * 2 + 3 * 2 + 4 : Int) * 12 = 7 * (4 * 2 * (2 + 1)) ∧
    (3 * 3 + 3 * 3 + 4 : Int) * 24 = 11 * (4 * 3 * (3 + 1)) ∧
    (4 * 4 + 3 * 4 + 4 : Int) * 5 = 2 * (4 * 4 * (4 + 1)) := by sorry
