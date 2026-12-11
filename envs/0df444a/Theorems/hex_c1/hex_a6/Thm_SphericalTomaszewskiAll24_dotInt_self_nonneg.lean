-- Prove2me | Theorems.hex_c1.hex_a6.Thm_SphericalTomaszewskiAll24_dotInt_self_nonneg
-- name    : SphericalTomaszewskiAll24.dotInt_self_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:46:12.549326+00:00
-- url     : https://prove2.me/theorems/c1a63dd7-5dfb-5f55-a9c9-a6fad2a8bf6c
-- title:
--   Dot Int self nonneg (ARR-2026-3SVNDQF5928BN9RJ)
-- statement:
--   Formalized theorem `SphericalTomaszewskiAll24.dotInt_self_nonneg` from **The Spherical Tomaszewski Theorem Across All Dimensions d = 6 through d = 24: Quartic Moment Minorants, Hadamard Cumulant Absorption, and Exact Rational Certification** (`ARR-2026-3SVNDQF5928BN9RJ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SphericalTomaszewskiAll24.lean` (`ARR-2026-3SVNDQF5928BN9RJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Spherical Tomaszewski Theorem Across All Dimensions d = 6 through d = 24: Quartic Moment Minorants, Hadamard Cumulant Absorption, and Exact Rational Certifi", AIRR.SCIENCE record ARR-2026-3SVNDQF5928BN9RJ, https://airr.science/papers/ARR-2026-3SVNDQF5928BN9RJ/ — lean/SphericalTomaszewskiAll24.lean#L210-L212

import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ

open SphericalTomaszewskiAll24

theorem SphericalTomaszewskiAll24.dotInt_self_nonneg : ∀ (xs : List Int), 0 ≤ dotInt xs xs := by sorry
