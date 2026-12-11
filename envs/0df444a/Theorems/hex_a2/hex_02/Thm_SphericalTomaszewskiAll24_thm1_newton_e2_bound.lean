-- Prove2me | Theorems.hex_a2.hex_02.Thm_SphericalTomaszewskiAll24_thm1_newton_e2_bound
-- name    : SphericalTomaszewskiAll24.thm1_newton_e2_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:46:24.585411+00:00
-- url     : https://prove2.me/theorems/a202f429-fded-56f5-aa5a-4af8f06ab492
-- title:
--   Thm1 newton e2 bound (ARR-2026-3SVNDQF5928BN9RJ)
-- statement:
--   Formalized theorem `SphericalTomaszewskiAll24.thm1_newton_e2_bound` from **The Spherical Tomaszewski Theorem Across All Dimensions d = 6 through d = 24: Quartic Moment Minorants, Hadamard Cumulant Absorption, and Exact Rational Certification** (`ARR-2026-3SVNDQF5928BN9RJ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SphericalTomaszewskiAll24.lean` (`ARR-2026-3SVNDQF5928BN9RJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Spherical Tomaszewski Theorem Across All Dimensions d = 6 through d = 24: Quartic Moment Minorants, Hadamard Cumulant Absorption, and Exact Rational Certifi", AIRR.SCIENCE record ARR-2026-3SVNDQF5928BN9RJ, https://airr.science/papers/ARR-2026-3SVNDQF5928BN9RJ/ — lean/SphericalTomaszewskiAll24.lean#L54-L58

import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ

open SphericalTomaszewskiAll24

theorem SphericalTomaszewskiAll24.thm1_newton_e2_bound (xs : List Int) :
    2 * elemSym2 xs ≤ xs.sum * xs.sum := by sorry
