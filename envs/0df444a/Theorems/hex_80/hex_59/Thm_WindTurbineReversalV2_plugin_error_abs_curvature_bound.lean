-- Prove2me | Theorems.hex_80.hex_59.Thm_WindTurbineReversalV2_plugin_error_abs_curvature_bound
-- name    : WindTurbineReversalV2.plugin_error_abs_curvature_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:04:07.865316+00:00
-- url     : https://prove2.me/theorems/8059cc9f-d20c-55c7-adc6-7f9d31ed799c
-- title:
--   Plugin error abs curvature bound: Theorem 7b (Triangle-Inequality Curvature-Budget Error Bound)
-- statement:
--   Theorem 7b (Triangle-Inequality Curvature-Budget Error Bound).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WindTurbineReversalV2.plugin_error_abs_curvature_bound` from `src/lean/WindTurbineReversalV2.lean` (`ARR-2026-76FTWW50T38K2RSY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals", AIRR.SCIENCE record ARR-2026-76FTWW50T38K2RSY, https://airr.science/papers/ARR-2026-76FTWW50T38K2RSY/ (DOI: 10.5281/zenodo.24658543) — src/lean/WindTurbineReversalV2.lean#L359-L391

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem WindTurbineReversalV2.plugin_error_abs_curvature_bound (w v knots jumps : Nat → Int) (d0 s0 : Int) (n m : Nat)
    (hw : ∀ i, i < n → 0 ≤ w i) :
    iabs (wSum w (fun i => hingeEval d0 s0 knots jumps m (v i)) n -
      (totW w n * d0 + s0 * wSum w v n +
        wSum jumps (fun j => ipos (wSum w v n - totW w n * knots j)) m)) ≤
    wSum (fun j => iabs (jumps j))
      (fun j => wSum w (fun i => ipos (v i - knots j)) n -
                ipos (wSum w v n - totW w n * knots j)) m := by sorry
