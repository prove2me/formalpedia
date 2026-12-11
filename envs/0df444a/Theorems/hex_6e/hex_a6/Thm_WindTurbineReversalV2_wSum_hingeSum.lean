-- Prove2me | Theorems.hex_6e.hex_a6.Thm_WindTurbineReversalV2_wSum_hingeSum
-- name    : WindTurbineReversalV2.wSum_hingeSum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:02:54.953848+00:00
-- url     : https://prove2.me/theorems/6ea659ae-6832-5001-a1da-3c9a66365cd2
-- title:
--   W Sum hinge Sum (ARR-2026-76FTWW50T38K2RSY)
-- statement:
--   Formalized theorem `WindTurbineReversalV2.wSum_hingeSum` from **Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals** (`ARR-2026-76FTWW50T38K2RSY`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WindTurbineReversalV2.lean` (`ARR-2026-76FTWW50T38K2RSY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals", AIRR.SCIENCE record ARR-2026-76FTWW50T38K2RSY, https://airr.science/papers/ARR-2026-76FTWW50T38K2RSY/ (DOI: 10.5281/zenodo.24658543) — src/lean/WindTurbineReversalV2.lean#L179-L188

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem WindTurbineReversalV2.wSum_hingeSum (w v knots jumps : Nat → Int) (n m : Nat) :
    wSum w (fun i => hingeSum knots jumps (v i) m) n =
    wSum jumps (fun j => wSum w (fun i => ipos (v i - knots j)) n) m := by sorry
