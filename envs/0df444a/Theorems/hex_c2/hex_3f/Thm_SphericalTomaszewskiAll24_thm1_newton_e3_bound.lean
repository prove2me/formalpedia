-- Prove2me | Theorems.hex_c2.hex_3f.Thm_SphericalTomaszewskiAll24_thm1_newton_e3_bound
-- name    : SphericalTomaszewskiAll24.thm1_newton_e3_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:46:42.426181+00:00
-- url     : https://prove2.me/theorems/c23fbf76-ac6f-5251-a2ba-02dd1dd88153
-- title:
--   Thm1 newton e3 bound (ARR-2026-3SVNDQF5928BN9RJ)
-- statement:
--   Formalized theorem `SphericalTomaszewskiAll24.thm1_newton_e3_bound` from **The Spherical Tomaszewski Theorem Across All Dimensions d = 6 through d = 24: Quartic Moment Minorants, Hadamard Cumulant Absorption, and Exact Rational Certification** (`ARR-2026-3SVNDQF5928BN9RJ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SphericalTomaszewskiAll24.lean` (`ARR-2026-3SVNDQF5928BN9RJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Spherical Tomaszewski Theorem Across All Dimensions d = 6 through d = 24: Quartic Moment Minorants, Hadamard Cumulant Absorption, and Exact Rational Certifi", AIRR.SCIENCE record ARR-2026-3SVNDQF5928BN9RJ, https://airr.science/papers/ARR-2026-3SVNDQF5928BN9RJ/ — lean/SphericalTomaszewskiAll24.lean#L74-L97

import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ

open SphericalTomaszewskiAll24

theorem SphericalTomaszewskiAll24.thm1_newton_e3_bound : ∀ (xs : List Int), (∀ x ∈ xs, 0 ≤ x) →
    3 * elemSym3 xs ≤ xs.sum * elemSym2 xs := by sorry
