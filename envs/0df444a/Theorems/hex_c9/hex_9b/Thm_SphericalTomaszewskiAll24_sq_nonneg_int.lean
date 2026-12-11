-- Prove2me | Theorems.hex_c9.hex_9b.Thm_SphericalTomaszewskiAll24_sq_nonneg_int
-- name    : SphericalTomaszewskiAll24.sq_nonneg_int
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:44:20.760403+00:00
-- url     : https://prove2.me/theorems/c99b8463-7ab4-53f8-b110-782f2f807312
-- title:
--   Sq nonneg int (ARR-2026-3SVNDQF5928BN9RJ)
-- statement:
--   Formalized theorem `SphericalTomaszewskiAll24.sq_nonneg_int` from **The Spherical Tomaszewski Theorem Across All Dimensions d = 6 through d = 24: Quartic Moment Minorants, Hadamard Cumulant Absorption, and Exact Rational Certification** (`ARR-2026-3SVNDQF5928BN9RJ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SphericalTomaszewskiAll24.lean` (`ARR-2026-3SVNDQF5928BN9RJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Spherical Tomaszewski Theorem Across All Dimensions d = 6 through d = 24: Quartic Moment Minorants, Hadamard Cumulant Absorption, and Exact Rational Certifi", AIRR.SCIENCE record ARR-2026-3SVNDQF5928BN9RJ, https://airr.science/papers/ARR-2026-3SVNDQF5928BN9RJ/ — lean/SphericalTomaszewskiAll24.lean#L12-L17

import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ

open SphericalTomaszewskiAll24

theorem SphericalTomaszewskiAll24.sq_nonneg_int (x : Int) : 0 ≤ x * x := by sorry
