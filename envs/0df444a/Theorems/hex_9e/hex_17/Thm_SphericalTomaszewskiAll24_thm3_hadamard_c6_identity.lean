-- Prove2me | Theorems.hex_9e.hex_17.Thm_SphericalTomaszewskiAll24_thm3_hadamard_c6_identity
-- name    : SphericalTomaszewskiAll24.thm3_hadamard_c6_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:45:31.987818+00:00
-- url     : https://prove2.me/theorems/9e178fe8-b1e3-575e-aefe-d0dbeef8defc
-- title:
--   Thm3 hadamard c6 identity (ARR-2026-3SVNDQF5928BN9RJ)
-- statement:
--   Formalized theorem `SphericalTomaszewskiAll24.thm3_hadamard_c6_identity` from **The Spherical Tomaszewski Theorem Across All Dimensions d = 6 through d = 24: Quartic Moment Minorants, Hadamard Cumulant Absorption, and Exact Rational Certification** (`ARR-2026-3SVNDQF5928BN9RJ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SphericalTomaszewskiAll24.lean` (`ARR-2026-3SVNDQF5928BN9RJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Spherical Tomaszewski Theorem Across All Dimensions d = 6 through d = 24: Quartic Moment Minorants, Hadamard Cumulant Absorption, and Exact Rational Certifi", AIRR.SCIENCE record ARR-2026-3SVNDQF5928BN9RJ, https://airr.science/papers/ARR-2026-3SVNDQF5928BN9RJ/ — lean/SphericalTomaszewskiAll24.lean#L192-L203

import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ

open SphericalTomaszewskiAll24

theorem SphericalTomaszewskiAll24.thm3_hadamard_c6_identity (d : Int) :
    -(d * d) + 3 * d * (d + 4) - 2 * (d + 2) * (d + 4) = -16 := by sorry
