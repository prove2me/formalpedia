-- Prove2me | Theorems.hex_56.hex_2f.Thm_WindTurbineReversalV2_curvature_sign_one_sided_jensen
-- name    : WindTurbineReversalV2.curvature_sign_one_sided_jensen
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:04:01.83598+00:00
-- url     : https://prove2.me/theorems/562f510a-2798-5669-a7b7-9c7bd235a977
-- title:
--   Curvature sign one sided jensen: Theorem 11 (Exact Curvature-Sign One-Sided Jensen Theorem)
-- statement:
--   Theorem 11 (Exact Curvature-Sign One-Sided Jensen Theorem).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WindTurbineReversalV2.curvature_sign_one_sided_jensen` from `src/lean/WindTurbineReversalV2.lean` (`ARR-2026-76FTWW50T38K2RSY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals", AIRR.SCIENCE record ARR-2026-76FTWW50T38K2RSY, https://airr.science/papers/ARR-2026-76FTWW50T38K2RSY/ (DOI: 10.5281/zenodo.24658543) — src/lean/WindTurbineReversalV2.lean#L457-L487

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem WindTurbineReversalV2.curvature_sign_one_sided_jensen (w v knots jumps : Nat → Int) (d0 s0 : Int) (n m : Nat)
    (hw : ∀ i, i < n → 0 ≤ w i) :
    ((∀ j, j < m → 0 ≤ jumps j) →
      totW w n * d0 + s0 * wSum w v n + wSum jumps (fun j => ipos (wSum w v n - totW w n * knots j)) m ≤
      wSum w (fun i => hingeEval d0 s0 knots jumps m (v i)) n) ∧
    ((∀ j, j < m → jumps j ≤ 0) →
      wSum w (fun i => hingeEval d0 s0 knots jumps m (v i)) n ≤
      totW w n * d0 + s0 * wSum w v n + wSum jumps (fun j => ipos (wSum w v n - totW w n * knots j)) m) := by sorry
