-- Prove2me | Theorems.hex_96.hex_aa.Thm_WindTurbineReversalV2_edmundson_madansky_hinge_upper
-- name    : WindTurbineReversalV2.edmundson_madansky_hinge_upper
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:03:07.45383+00:00
-- url     : https://prove2.me/theorems/96aa63d3-3bd5-56fe-b75a-88b5a8236534
-- title:
--   Edmundson madansky hinge upper: Theorem 4 (Exact Edmundson-Madansky Support-Only Upper Bound for Every Hinge)
-- statement:
--   Theorem 4 (Exact Edmundson-Madansky Support-Only Upper Bound for Every Hinge).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WindTurbineReversalV2.edmundson_madansky_hinge_upper` from `src/lean/WindTurbineReversalV2.lean` (`ARR-2026-76FTWW50T38K2RSY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals", AIRR.SCIENCE record ARR-2026-76FTWW50T38K2RSY, https://airr.science/papers/ARR-2026-76FTWW50T38K2RSY/ (DOI: 10.5281/zenodo.24658543) — src/lean/WindTurbineReversalV2.lean#L230-L253

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem WindTurbineReversalV2.edmundson_madansky_hinge_upper (w v : Nat → Int) (n : Nat) (l h k : Int)
    (hw : ∀ i, i < n → 0 ≤ w i)
    (hsupp : ∀ i, i < n → l ≤ v i ∧ v i ≤ h)
    (hk : l ≤ k ∧ k ≤ h) :
    (h - l) * wSum w (fun i => ipos (v i - k)) n ≤
    (h - k) * (wSum w v n - totW w n * l) := by sorry
