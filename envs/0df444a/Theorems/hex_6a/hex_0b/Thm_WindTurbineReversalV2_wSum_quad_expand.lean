-- Prove2me | Theorems.hex_6a.hex_0b.Thm_WindTurbineReversalV2_wSum_quad_expand
-- name    : WindTurbineReversalV2.wSum_quad_expand
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:01:17.45485+00:00
-- url     : https://prove2.me/theorems/6a0be325-4212-5441-a06e-7a428898fb84
-- title:
--   W Sum quad expand (ARR-2026-76FTWW50T38K2RSY)
-- statement:
--   Formalized theorem `WindTurbineReversalV2.wSum_quad_expand` from **Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals** (`ARR-2026-76FTWW50T38K2RSY`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WindTurbineReversalV2.lean` (`ARR-2026-76FTWW50T38K2RSY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals", AIRR.SCIENCE record ARR-2026-76FTWW50T38K2RSY, https://airr.science/papers/ARR-2026-76FTWW50T38K2RSY/ (DOI: 10.5281/zenodo.24658543) — src/lean/WindTurbineReversalV2.lean#L134-L141

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem WindTurbineReversalV2.wSum_quad_expand (w x : Nat → Int) (c : Int) (n : Nat) :
    wSum w (fun i => (x i - c) * (x i - c)) n =
    wSum w (fun i => x i * x i) n - 2 * c * wSum w x n + totW w n * (c * c) := by sorry
