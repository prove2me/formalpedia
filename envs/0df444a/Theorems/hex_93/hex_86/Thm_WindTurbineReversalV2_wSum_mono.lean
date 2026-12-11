-- Prove2me | Theorems.hex_93.hex_86.Thm_WindTurbineReversalV2_wSum_mono
-- name    : WindTurbineReversalV2.wSum_mono
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:01:11.254225+00:00
-- url     : https://prove2.me/theorems/93860189-2a56-5a9d-9629-0c22b0233faf
-- title:
--   W Sum mono (ARR-2026-76FTWW50T38K2RSY)
-- statement:
--   Formalized theorem `WindTurbineReversalV2.wSum_mono` from **Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals** (`ARR-2026-76FTWW50T38K2RSY`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WindTurbineReversalV2.lean` (`ARR-2026-76FTWW50T38K2RSY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals", AIRR.SCIENCE record ARR-2026-76FTWW50T38K2RSY, https://airr.science/papers/ARR-2026-76FTWW50T38K2RSY/ (DOI: 10.5281/zenodo.24658543) — src/lean/WindTurbineReversalV2.lean#L122-L132

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem WindTurbineReversalV2.wSum_mono (w f g : Nat → Int) (n : Nat)
    (hw : ∀ i, i < n → 0 ≤ w i) (hfg : ∀ i, i < n → f i ≤ g i) :
    wSum w f n ≤ wSum w g n := by sorry
