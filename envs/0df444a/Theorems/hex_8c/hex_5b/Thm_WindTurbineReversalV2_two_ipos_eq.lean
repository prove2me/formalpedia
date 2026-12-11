-- Prove2me | Theorems.hex_8c.hex_5b.Thm_WindTurbineReversalV2_two_ipos_eq
-- name    : WindTurbineReversalV2.two_ipos_eq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:59:57.263268+00:00
-- url     : https://prove2.me/theorems/8c5b61a4-8d3f-55f6-8c2a-5f9ccbbb2cb7
-- title:
--   Two ipos eq (ARR-2026-76FTWW50T38K2RSY)
-- statement:
--   Formalized theorem `WindTurbineReversalV2.two_ipos_eq` from **Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals** (`ARR-2026-76FTWW50T38K2RSY`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WindTurbineReversalV2.lean` (`ARR-2026-76FTWW50T38K2RSY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals", AIRR.SCIENCE record ARR-2026-76FTWW50T38K2RSY, https://airr.science/papers/ARR-2026-76FTWW50T38K2RSY/ (DOI: 10.5281/zenodo.24658543) — src/lean/WindTurbineReversalV2.lean#L44-L45

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem WindTurbineReversalV2.two_ipos_eq (x : Int) : 2 * ipos x = x + iabs x := by sorry
