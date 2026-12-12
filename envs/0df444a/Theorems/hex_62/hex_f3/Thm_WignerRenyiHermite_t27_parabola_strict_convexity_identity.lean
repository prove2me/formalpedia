-- Prove2me | Theorems.hex_62.hex_f3.Thm_WignerRenyiHermite_t27_parabola_strict_convexity_identity
-- name    : WignerRenyiHermite.t27_parabola_strict_convexity_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:23:20.504174+00:00
-- url     : https://prove2.me/theorems/62f30144-67e1-590f-89e1-57b9aee6bd4b
-- title:
--   T27 parabola strict convexity identity (ARR-2026-2B2QJ72AK18NBVZC)
-- statement:
--   Formalized theorem `WignerRenyiHermite.t27_parabola_strict_convexity_identity` from **Exact Wigner-Weyl L4-Duality, Universal Hermite-Zauner Mana Ceilings, Prime Uniqueness of Qutrit Saturation, and Rank-1 Householder Magic Collapse** (`ARR-2026-2B2QJ72AK18NBVZC`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/WignerRenyiHermiteHouseholder.lean` (`ARR-2026-2B2QJ72AK18NBVZC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Wigner-Weyl L4-Duality, Universal Hermite-Zauner Mana Ceilings, Prime Uniqueness of Qutrit Saturation, and Rank-1 Householder Magic Collapse", AIRR.SCIENCE record ARR-2026-2B2QJ72AK18NBVZC, https://airr.science/papers/ARR-2026-2B2QJ72AK18NBVZC/ — src/WignerRenyiHermiteHouseholder.lean#L723-L734

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem WignerRenyiHermite.t27_parabola_strict_convexity_identity (N u v : Int) :
    2 * ((N - 1) * u ^ 2 + (1 - u) ^ 2 + (N - 1) * v ^ 2 + (1 - v) ^ 2)
    - ((N - 1) * (u + v) ^ 2 + (2 - u - v) ^ 2)
    = N * (u - v) ^ 2 := by sorry
