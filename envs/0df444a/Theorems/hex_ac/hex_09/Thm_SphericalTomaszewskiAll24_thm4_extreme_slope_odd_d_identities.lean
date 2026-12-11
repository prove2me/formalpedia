-- Prove2me | Theorems.hex_ac.hex_09.Thm_SphericalTomaszewskiAll24_thm4_extreme_slope_odd_d_identities
-- name    : SphericalTomaszewskiAll24.thm4_extreme_slope_odd_d_identities
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:45:55.016772+00:00
-- url     : https://prove2.me/theorems/ac09ebf1-5a2f-5b05-bce9-34cd11ffad87
-- title:
--   Thm4 extreme slope odd d identities (ARR-2026-3SVNDQF5928BN9RJ)
-- statement:
--   Formalized theorem `SphericalTomaszewskiAll24.thm4_extreme_slope_odd_d_identities` from **The Spherical Tomaszewski Theorem Across All Dimensions d = 6 through d = 24: Quartic Moment Minorants, Hadamard Cumulant Absorption, and Exact Rational Certification** (`ARR-2026-3SVNDQF5928BN9RJ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SphericalTomaszewskiAll24.lean` (`ARR-2026-3SVNDQF5928BN9RJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Spherical Tomaszewski Theorem Across All Dimensions d = 6 through d = 24: Quartic Moment Minorants, Hadamard Cumulant Absorption, and Exact Rational Certifi", AIRR.SCIENCE record ARR-2026-3SVNDQF5928BN9RJ, https://airr.science/papers/ARR-2026-3SVNDQF5928BN9RJ/ — lean/SphericalTomaszewskiAll24.lean#L337-L343

import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ

open SphericalTomaszewskiAll24

theorem SphericalTomaszewskiAll24.thm4_extreme_slope_odd_d_identities :
    (1 * 1 * 2 * 6 = 4 * 3 * 1) ∧
    (9 * 4 * 4 * 35 = 16 * 7 * 15 * 3) ∧
    (225 * 16 * 16 * 77 = 256 * 11 * 315 * 5) ∧
    (1225 * 64 * 32 * 1287 = 1024 * 15 * 3003 * 70) ∧
    (1 * 35 > 3 * 6 ∧ 3 * 77 > 5 * 35 ∧ 5 * 1287 > 70 * 77) := by sorry
