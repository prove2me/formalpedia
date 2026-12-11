-- Prove2me | Theorems.hex_97.hex_11.Thm_WindTurbineReversalV2_weighted_cauchy_schwarz
-- name    : WindTurbineReversalV2.weighted_cauchy_schwarz
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:02:48.090565+00:00
-- url     : https://prove2.me/theorems/9711dba5-920c-5ebb-a28a-a7a6cdfacf3b
-- title:
--   Weighted cauchy schwarz: Theorem 0 (Weighted Discrete Cauchy-Schwarz Inequality):
-- statement:
--   Theorem 0 (Weighted Discrete Cauchy-Schwarz Inequality):
--       For ALL nonnegative weights `w_i >= 0` and ALL values `x_i`:
--       `(∑ w_i x_i)^2 <= (∑ w_i) * (∑ w_i x_i^2)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WindTurbineReversalV2.weighted_cauchy_schwarz` from `src/lean/WindTurbineReversalV2.lean` (`ARR-2026-76FTWW50T38K2RSY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals", AIRR.SCIENCE record ARR-2026-76FTWW50T38K2RSY, https://airr.science/papers/ARR-2026-76FTWW50T38K2RSY/ (DOI: 10.5281/zenodo.24658543) — src/lean/WindTurbineReversalV2.lean#L143-L168

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem WindTurbineReversalV2.weighted_cauchy_schwarz (w x : Nat → Int) (n : Nat) (hw : ∀ i, i < n → 0 ≤ w i) :
    wSum w x n * wSum w x n ≤ totW w n * wSum w (fun i => x i * x i) n := by sorry
