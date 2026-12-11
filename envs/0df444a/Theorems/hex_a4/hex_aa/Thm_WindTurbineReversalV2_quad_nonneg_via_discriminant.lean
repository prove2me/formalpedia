-- Prove2me | Theorems.hex_a4.hex_aa.Thm_WindTurbineReversalV2_quad_nonneg_via_discriminant
-- name    : WindTurbineReversalV2.quad_nonneg_via_discriminant
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:03:25.696709+00:00
-- url     : https://prove2.me/theorems/a4aa09ef-ab4f-57e9-84a9-a55affb5833c
-- title:
--   Quad nonneg via discriminant: Theorem 13a (Convex Quadratic Discriminant Nonnegativity — Continuum Certificate):
-- statement:
--   Theorem 13a (Convex Quadratic Discriminant Nonnegativity — Continuum Certificate):
--       If `A > 0` and `4 * A * C - B * B >= 0`, then for EVERY `v`:
--       `A * v^2 + B * v + C >= 0`, proved via `4*A*(A*v^2 + B*v + C) = (2*A*v + B)^2 + (4*A*C - B^2) >= 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WindTurbineReversalV2.quad_nonneg_via_discriminant` from `src/lean/WindTurbineReversalV2.lean` (`ARR-2026-76FTWW50T38K2RSY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals", AIRR.SCIENCE record ARR-2026-76FTWW50T38K2RSY, https://airr.science/papers/ARR-2026-76FTWW50T38K2RSY/ (DOI: 10.5281/zenodo.24658543) — src/lean/WindTurbineReversalV2.lean#L590-L605

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem WindTurbineReversalV2.quad_nonneg_via_discriminant (A B C v : Int) (hA : 0 < A) (hdisc : 0 ≤ 4 * A * C - B * B) :
    0 ≤ A * v * v + B * v + C := by sorry
