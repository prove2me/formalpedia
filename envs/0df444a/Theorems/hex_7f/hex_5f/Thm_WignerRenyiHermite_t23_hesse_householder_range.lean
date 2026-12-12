-- Prove2me | Theorems.hex_7f.hex_5f.Thm_WignerRenyiHermite_t23_hesse_householder_range
-- name    : WignerRenyiHermite.t23_hesse_householder_range
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:23:01.994253+00:00
-- url     : https://prove2.me/theorems/7f5f3d6d-7dff-503f-bdf0-c55089ba66b2
-- title:
--   T23 hesse householder range (ARR-2026-2B2QJ72AK18NBVZC)
-- statement:
--   Formalized theorem `WignerRenyiHermite.t23_hesse_householder_range` from **Exact Wigner-Weyl L4-Duality, Universal Hermite-Zauner Mana Ceilings, Prime Uniqueness of Qutrit Saturation, and Rank-1 Householder Magic Collapse** (`ARR-2026-2B2QJ72AK18NBVZC`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/WignerRenyiHermiteHouseholder.lean` (`ARR-2026-2B2QJ72AK18NBVZC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Wigner-Weyl L4-Duality, Universal Hermite-Zauner Mana Ceilings, Prime Uniqueness of Qutrit Saturation, and Rank-1 Householder Magic Collapse", AIRR.SCIENCE record ARR-2026-2B2QJ72AK18NBVZC, https://airr.science/papers/ARR-2026-2B2QJ72AK18NBVZC/ — src/WignerRenyiHermiteHouseholder.lean#L670-L691

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem WignerRenyiHermite.t23_hesse_householder_range (c : Int) (hlo : -1 ≤ c) (hhi : c ≤ 1) :
    144 ≤ 16 * (2 * c + 1) ^ 2 + 144 ∧
    16 * (2 * c + 1) ^ 2 + 144 ≤ 288 := by sorry
