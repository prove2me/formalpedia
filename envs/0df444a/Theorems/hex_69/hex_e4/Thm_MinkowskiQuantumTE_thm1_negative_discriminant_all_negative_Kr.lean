-- Prove2me | Theorems.hex_69.hex_e4.Thm_MinkowskiQuantumTE_thm1_negative_discriminant_all_negative_Kr
-- name    : MinkowskiQuantumTE.thm1_negative_discriminant_all_negative_Kr
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T18:24:32.940395+00:00
-- url     : https://prove2.me/theorems/69e40f88-92ea-5784-a64d-7728069e3266
-- title:
--   Thm1 negative discriminant all negative Kr: Theorem 1: For all `r >= 3`, on `(K_r, -1)` with `2m = r(r - 1)` and `y = (r - 1)^2`,
-- statement:
--   Theorem 1: For all `r >= 3`, on `(K_r, -1)` with `2m = r(r - 1)` and `y = (r - 1)^2`,
--       the scaled Tang-Elphick discriminant `4*((m + 1 - y)^2 - 4*(y - 1)*(y - m))`
--       is strictly negative, with exact nonneg-coefficient expansion in `t = r - 3 >= 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MinkowskiQuantumTE.thm1_negative_discriminant_all_negative_Kr` from `src/lean/MinkowskiQuantumTangElphickCore.lean` (`ARR-2026-7A2WZF6ER18X3BT0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Minkowski Light-Cone Obstructions, Four-Tier Division-Algebra Separation, and Quadratic Breakdown of the Tang-Elphick-Xu-Zhou Chromatic-Size-Eigenvalue Bound", AIRR.SCIENCE record ARR-2026-7A2WZF6ER18X3BT0, https://airr.science/papers/ARR-2026-7A2WZF6ER18X3BT0/ â€” src/lean/MinkowskiQuantumTangElphickCore.lean#L52-L127

import Definitions.hex_d6.hex_37.Def_MinkowskiQuantumTangElphickCore_8X3BT0

open MinkowskiQuantumTE MinkowskiQuantumTE.ZQ MinkowskiQuantumTE.ZG

theorem MinkowskiQuantumTE.thm1_negative_discriminant_all_negative_Kr (r : Int) (hr : r ≥ 3) :
    let t := r - 3
    let lhs := (r * (r - 1) + 2 - 2 * (r - 1) * (r - 1)) * (r * (r - 1) + 2 - 2 * (r - 1) * (r - 1))
    let rhs := 8 * ((r - 1) * (r - 1) - 1) * (r - 1) * (r - 2)
    lhs < rhs ∧
    rhs - lhs = 48 + 136 * t + 127 * (t * t) + 50 * (t * t * t) + 7 * (t * t * t * t) := by sorry
