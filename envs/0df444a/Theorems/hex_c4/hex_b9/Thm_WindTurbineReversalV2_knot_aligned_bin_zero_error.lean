-- Prove2me | Theorems.hex_c4.hex_b9.Thm_WindTurbineReversalV2_knot_aligned_bin_zero_error
-- name    : WindTurbineReversalV2.knot_aligned_bin_zero_error
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:03:13.670201+00:00
-- url     : https://prove2.me/theorems/c4b980ea-8b8a-5844-a8ae-52a55b212f1d
-- title:
--   Knot aligned bin zero error: Theorem 8 (Exact Zero-Error Knot-Aligned Partition Theorem)
-- statement:
--   Theorem 8 (Exact Zero-Error Knot-Aligned Partition Theorem).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WindTurbineReversalV2.knot_aligned_bin_zero_error` from `src/lean/WindTurbineReversalV2.lean` (`ARR-2026-76FTWW50T38K2RSY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals", AIRR.SCIENCE record ARR-2026-76FTWW50T38K2RSY, https://airr.science/papers/ARR-2026-76FTWW50T38K2RSY/ (DOI: 10.5281/zenodo.24658543) — src/lean/WindTurbineReversalV2.lean#L393-L421

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem WindTurbineReversalV2.knot_aligned_bin_zero_error (w v : Nat → Int) (n : Nat) (l h k : Int)
    (hw : ∀ i, i < n → 0 ≤ w i)
    (hsupp : ∀ i, i < n → l ≤ v i ∧ v i ≤ h)
    (hno_split : k ≤ l ∨ h ≤ k) :
    wSum w (fun i => ipos (v i - k)) n = ipos (wSum w v n - totW w n * k) := by sorry
