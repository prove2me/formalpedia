-- Prove2me | Theorems.hex_8e.hex_aa.Thm_WindTurbineReversalV2_wSum_const
-- name    : WindTurbineReversalV2.wSum_const
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:00:41.868043+00:00
-- url     : https://prove2.me/theorems/8eaaf048-d6ed-5947-9262-bcae7c29d70d
-- title:
--   W Sum const (ARR-2026-76FTWW50T38K2RSY)
-- statement:
--   Formalized theorem `WindTurbineReversalV2.wSum_const` from **Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals** (`ARR-2026-76FTWW50T38K2RSY`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WindTurbineReversalV2.lean` (`ARR-2026-76FTWW50T38K2RSY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals", AIRR.SCIENCE record ARR-2026-76FTWW50T38K2RSY, https://airr.science/papers/ARR-2026-76FTWW50T38K2RSY/ (DOI: 10.5281/zenodo.24658543) — src/lean/WindTurbineReversalV2.lean#L98-L102

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem WindTurbineReversalV2.wSum_const (w : Nat → Int) (c : Int) (n : Nat) :
    wSum w (fun _ => c) n = totW w n * c := by sorry
