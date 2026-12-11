-- Prove2me | Theorems.hex_7d.hex_71.Thm_SphericalTomaszewskiAll24_thm1_elemSym2_identity
-- name    : SphericalTomaszewskiAll24.thm1_elemSym2_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:44:42.137749+00:00
-- url     : https://prove2.me/theorems/7d7192a9-d8de-5ef2-b33c-234be082e8a4
-- title:
--   Thm1 elem Sym2 identity (ARR-2026-3SVNDQF5928BN9RJ)
-- statement:
--   Formalized theorem `SphericalTomaszewskiAll24.thm1_elemSym2_identity` from **The Spherical Tomaszewski Theorem Across All Dimensions d = 6 through d = 24: Quartic Moment Minorants, Hadamard Cumulant Absorption, and Exact Rational Certification** (`ARR-2026-3SVNDQF5928BN9RJ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SphericalTomaszewskiAll24.lean` (`ARR-2026-3SVNDQF5928BN9RJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Spherical Tomaszewski Theorem Across All Dimensions d = 6 through d = 24: Quartic Moment Minorants, Hadamard Cumulant Absorption, and Exact Rational Certifi", AIRR.SCIENCE record ARR-2026-3SVNDQF5928BN9RJ, https://airr.science/papers/ARR-2026-3SVNDQF5928BN9RJ/ — lean/SphericalTomaszewskiAll24.lean#L42-L52

import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ

open SphericalTomaszewskiAll24

theorem SphericalTomaszewskiAll24.thm1_elemSym2_identity : ∀ (xs : List Int),
    2 * elemSym2 xs + (xs.map (fun x => x * x)).sum = xs.sum * xs.sum := by sorry
