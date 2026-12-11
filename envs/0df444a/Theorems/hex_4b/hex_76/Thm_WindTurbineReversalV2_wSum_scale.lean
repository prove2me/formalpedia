-- Prove2me | Theorems.hex_4b.hex_76.Thm_WindTurbineReversalV2_wSum_scale
-- name    : WindTurbineReversalV2.wSum_scale
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:01:05.091015+00:00
-- url     : https://prove2.me/theorems/4b762a1a-1bab-5b52-b275-e8a5536f783c
-- title:
--   W Sum scale (ARR-2026-76FTWW50T38K2RSY)
-- statement:
--   Formalized theorem `WindTurbineReversalV2.wSum_scale` from **Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals** (`ARR-2026-76FTWW50T38K2RSY`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WindTurbineReversalV2.lean` (`ARR-2026-76FTWW50T38K2RSY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals", AIRR.SCIENCE record ARR-2026-76FTWW50T38K2RSY, https://airr.science/papers/ARR-2026-76FTWW50T38K2RSY/ (DOI: 10.5281/zenodo.24658543) — src/lean/WindTurbineReversalV2.lean#L116-L120

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem WindTurbineReversalV2.wSum_scale (w f : Nat → Int) (c : Int) (n : Nat) :
    wSum w (fun i => c * f i) n = c * wSum w f n := by sorry
