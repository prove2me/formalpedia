-- Prove2me | Theorems.hex_83.hex_39.Thm_SphericalTomaszewskiAll24_thm3_moment_M4_sq_le_M2_M6
-- name    : SphericalTomaszewskiAll24.thm3_moment_M4_sq_le_M2_M6
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:46:48.431261+00:00
-- url     : https://prove2.me/theorems/8339e789-6b73-5764-b06c-d1aac0049ad7
-- title:
--   Thm3 moment M4 sq le M2 M6 (ARR-2026-3SVNDQF5928BN9RJ)
-- statement:
--   Formalized theorem `SphericalTomaszewskiAll24.thm3_moment_M4_sq_le_M2_M6` from **The Spherical Tomaszewski Theorem Across All Dimensions d = 6 through d = 24: Quartic Moment Minorants, Hadamard Cumulant Absorption, and Exact Rational Certification** (`ARR-2026-3SVNDQF5928BN9RJ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SphericalTomaszewskiAll24.lean` (`ARR-2026-3SVNDQF5928BN9RJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Spherical Tomaszewski Theorem Across All Dimensions d = 6 through d = 24: Quartic Moment Minorants, Hadamard Cumulant Absorption, and Exact Rational Certifi", AIRR.SCIENCE record ARR-2026-3SVNDQF5928BN9RJ, https://airr.science/papers/ARR-2026-3SVNDQF5928BN9RJ/ — lean/SphericalTomaszewskiAll24.lean#L300-L305

import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ

open SphericalTomaszewskiAll24

theorem SphericalTomaszewskiAll24.thm3_moment_M4_sq_le_M2_M6 (xs : List Int) :
    let m2 := dotInt xs xs
    let m4 := dotInt xs (xs.map (fun x => x * x * x))
    let m6 := dotInt (xs.map (fun x => x * x * x)) (xs.map (fun x => x * x * x))
    m4 * m4 ≤ m2 * m6 := by sorry
