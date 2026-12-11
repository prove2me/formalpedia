-- Prove2me | Theorems.hex_b0.hex_f8.Thm_WindTurbineReversalV2_iabs_mul_nonneg_left
-- name    : WindTurbineReversalV2.iabs_mul_nonneg_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:00:35.930183+00:00
-- url     : https://prove2.me/theorems/b0f834cd-fcdd-5c01-9e18-e5d8fefd78b9
-- title:
--   Iabs mul nonneg left (ARR-2026-76FTWW50T38K2RSY)
-- statement:
--   Formalized theorem `WindTurbineReversalV2.iabs_mul_nonneg_left` from **Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals** (`ARR-2026-76FTWW50T38K2RSY`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WindTurbineReversalV2.lean` (`ARR-2026-76FTWW50T38K2RSY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals", AIRR.SCIENCE record ARR-2026-76FTWW50T38K2RSY, https://airr.science/papers/ARR-2026-76FTWW50T38K2RSY/ (DOI: 10.5281/zenodo.24658543) — src/lean/WindTurbineReversalV2.lean#L69-L84

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem WindTurbineReversalV2.iabs_mul_nonneg_left {c x : Int} (hc : 0 ≤ c) :
    iabs (c * x) = c * iabs x := by sorry
