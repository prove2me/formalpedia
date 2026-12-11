-- Prove2me | Theorems.hex_c9.hex_c1.Thm_SphericalTomaszewskiAll24_sum_sq_nonneg
-- name    : SphericalTomaszewskiAll24.sum_sq_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:46:00.577452+00:00
-- url     : https://prove2.me/theorems/c9c11e64-76cd-5e7e-a657-e2e6984802bc
-- title:
--   Sum sq nonneg (ARR-2026-3SVNDQF5928BN9RJ)
-- statement:
--   Formalized theorem `SphericalTomaszewskiAll24.sum_sq_nonneg` from **The Spherical Tomaszewski Theorem Across All Dimensions d = 6 through d = 24: Quartic Moment Minorants, Hadamard Cumulant Absorption, and Exact Rational Certification** (`ARR-2026-3SVNDQF5928BN9RJ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SphericalTomaszewskiAll24.lean` (`ARR-2026-3SVNDQF5928BN9RJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Spherical Tomaszewski Theorem Across All Dimensions d = 6 through d = 24: Quartic Moment Minorants, Hadamard Cumulant Absorption, and Exact Rational Certifi", AIRR.SCIENCE record ARR-2026-3SVNDQF5928BN9RJ, https://airr.science/papers/ARR-2026-3SVNDQF5928BN9RJ/ — lean/SphericalTomaszewskiAll24.lean#L38-L40

import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ

open SphericalTomaszewskiAll24

theorem SphericalTomaszewskiAll24.sum_sq_nonneg : ∀ (xs : List Int), 0 ≤ (xs.map (fun x => x * x)).sum := by sorry
