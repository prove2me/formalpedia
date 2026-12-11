-- Prove2me | Theorems.hex_d3.hex_8d.Thm_WindTurbineReversalV2_wSum_add
-- name    : WindTurbineReversalV2.wSum_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:00:48.318729+00:00
-- url     : https://prove2.me/theorems/d38d7c7c-ec7c-5655-9a72-2750437b2d32
-- title:
--   W Sum add (ARR-2026-76FTWW50T38K2RSY)
-- statement:
--   Formalized theorem `WindTurbineReversalV2.wSum_add` from **Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals** (`ARR-2026-76FTWW50T38K2RSY`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WindTurbineReversalV2.lean` (`ARR-2026-76FTWW50T38K2RSY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals", AIRR.SCIENCE record ARR-2026-76FTWW50T38K2RSY, https://airr.science/papers/ARR-2026-76FTWW50T38K2RSY/ (DOI: 10.5281/zenodo.24658543) — src/lean/WindTurbineReversalV2.lean#L104-L108

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem WindTurbineReversalV2.wSum_add (w f g : Nat → Int) (n : Nat) :
    wSum w (fun i => f i + g i) n = wSum w f n + wSum w g n := by sorry
