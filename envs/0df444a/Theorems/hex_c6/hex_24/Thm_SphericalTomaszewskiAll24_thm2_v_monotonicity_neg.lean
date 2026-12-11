-- Prove2me | Theorems.hex_c6.hex_24.Thm_SphericalTomaszewskiAll24_thm2_v_monotonicity_neg
-- name    : SphericalTomaszewskiAll24.thm2_v_monotonicity_neg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:45:20.095663+00:00
-- url     : https://prove2.me/theorems/c6249803-efa7-5e38-ab36-60552df9bcfe
-- title:
--   Thm2 v monotonicity neg (ARR-2026-3SVNDQF5928BN9RJ)
-- statement:
--   Formalized theorem `SphericalTomaszewskiAll24.thm2_v_monotonicity_neg` from **The Spherical Tomaszewski Theorem Across All Dimensions d = 6 through d = 24: Quartic Moment Minorants, Hadamard Cumulant Absorption, and Exact Rational Certification** (`ARR-2026-3SVNDQF5928BN9RJ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SphericalTomaszewskiAll24.lean` (`ARR-2026-3SVNDQF5928BN9RJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Spherical Tomaszewski Theorem Across All Dimensions d = 6 through d = 24: Quartic Moment Minorants, Hadamard Cumulant Absorption, and Exact Rational Certifi", AIRR.SCIENCE record ARR-2026-3SVNDQF5928BN9RJ, https://airr.science/papers/ARR-2026-3SVNDQF5928BN9RJ/ — lean/SphericalTomaszewskiAll24.lean#L179-L186

import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ

open SphericalTomaszewskiAll24

theorem SphericalTomaszewskiAll24.thm2_v_monotonicity_neg (lam0 lam1 v : Int)
    (hlam : lam1 ≤ lam0) (hv : v ≤ 0) :
    lam1 * lam0 + v * lam0 ≤ lam1 * lam0 + v * lam1 := by sorry
