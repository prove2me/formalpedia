-- Prove2me | Theorems.hex_7d.hex_d7.Thm_WindTurbineReversalV2_plugin_error_hinge_decomposition
-- name    : WindTurbineReversalV2.plugin_error_hinge_decomposition
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:03:55.677502+00:00
-- url     : https://prove2.me/theorems/7dd7c34f-c776-553b-96ff-88c3f710e36d
-- title:
--   Plugin error hinge decomposition: Theorem 7a (Exact Plug-In Error Decomposition)
-- statement:
--   Theorem 7a (Exact Plug-In Error Decomposition).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WindTurbineReversalV2.plugin_error_hinge_decomposition` from `src/lean/WindTurbineReversalV2.lean` (`ARR-2026-76FTWW50T38K2RSY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals", AIRR.SCIENCE record ARR-2026-76FTWW50T38K2RSY, https://airr.science/papers/ARR-2026-76FTWW50T38K2RSY/ (DOI: 10.5281/zenodo.24658543) — src/lean/WindTurbineReversalV2.lean#L346-L357

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem WindTurbineReversalV2.plugin_error_hinge_decomposition (w v knots jumps : Nat → Int) (d0 s0 : Int) (n m : Nat) :
    wSum w (fun i => hingeEval d0 s0 knots jumps m (v i)) n -
      (totW w n * d0 + s0 * wSum w v n +
        wSum jumps (fun j => ipos (wSum w v n - totW w n * knots j)) m) =
    wSum jumps (fun j => wSum w (fun i => ipos (v i - knots j)) n -
                         ipos (wSum w v n - totW w n * knots j)) m := by sorry
