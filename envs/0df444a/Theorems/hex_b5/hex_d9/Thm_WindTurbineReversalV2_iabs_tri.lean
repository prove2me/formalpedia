-- Prove2me | Theorems.hex_b5.hex_d9.Thm_WindTurbineReversalV2_iabs_tri
-- name    : WindTurbineReversalV2.iabs_tri
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:00:08.782735+00:00
-- url     : https://prove2.me/theorems/b5d9e342-5f42-5c81-b0fe-31aa43f10b8d
-- title:
--   Iabs tri (ARR-2026-76FTWW50T38K2RSY)
-- statement:
--   Formalized theorem `WindTurbineReversalV2.iabs_tri` from **Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals** (`ARR-2026-76FTWW50T38K2RSY`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WindTurbineReversalV2.lean` (`ARR-2026-76FTWW50T38K2RSY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals", AIRR.SCIENCE record ARR-2026-76FTWW50T38K2RSY, https://airr.science/papers/ARR-2026-76FTWW50T38K2RSY/ (DOI: 10.5281/zenodo.24658543) — src/lean/WindTurbineReversalV2.lean#L47-L48

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem WindTurbineReversalV2.iabs_tri (a b : Int) : iabs (a + b) ≤ iabs a + iabs b := by sorry
