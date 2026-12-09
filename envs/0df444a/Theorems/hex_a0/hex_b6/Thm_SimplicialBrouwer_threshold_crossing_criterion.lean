-- Prove2me | Theorems.hex_a0.hex_b6.Thm_SimplicialBrouwer_threshold_crossing_criterion
-- name    : SimplicialBrouwer.threshold_crossing_criterion
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:39:41.906827+00:00
-- url     : https://prove2.me/theorems/a0b600ba-2331-5416-8621-2cf25b57a363
-- title:
--   Threshold crossing criterion: Theorem 5 (Exact Threshold Criterion `y_* ≥ y_peak ↔ k ≥ 1 + 2*r*(r+1)/(r-1)^2`):
-- statement:
--   Theorem 5 (Exact Threshold Criterion `y_* ≥ y_peak ↔ k ≥ 1 + 2*r*(r+1)/(r-1)^2`):
--   For the crossing quadratic `h(y) = r*y^2 - s*y - k*(k-1)/2` with `s^2 = r*(r+1)*k`
--   and parabola peak `y_peak = s / (r - 1)`:
--     `2 * (r - 1)^2 * h(y_peak) = k * (2 * r * (r + 1) - (r - 1)^2 * (k - 1))`.
--   Hence `h(y_peak) ≤ 0` iff `(r - 1)^2 * (k - 1) ≥ 2 * r * (r + 1)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SimplicialBrouwer.threshold_crossing_criterion` from `src/lean/SimplicialBrouwerCore.lean` (`ARR-2026-3WB7A9JV2K8BWBY5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Vertex-Count-Free Simplicial and Hermitian Brouwer Inequalities: Exact Dimension Thresholds, Quadratic Sharpness on Cones, and Universal Coboundary Bounds", AIRR.SCIENCE record ARR-2026-3WB7A9JV2K8BWBY5, https://airr.science/papers/ARR-2026-3WB7A9JV2K8BWBY5/ (DOI: 10.5281/zenodo.24731546) â€” src/lean/SimplicialBrouwerCore.lean#L135-L156

import Definitions.hex_15.hex_22.Def_SimplicialBrouwerCore_8BWBY5

open SimplicialBrouwer

theorem SimplicialBrouwer.threshold_crossing_criterion (r k : Int) :
    2 * r * (r * (r + 1) * k) - 2 * (r - 1) * (r * (r + 1) * k) -
        (r - 1) * (r - 1) * (k * (k - 1)) =
      k * (2 * r * (r + 1) - (r - 1) * (r - 1) * (k - 1)) := by sorry
