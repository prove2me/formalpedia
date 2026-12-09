-- Prove2me | Theorems.hex_7f.hex_ec.Thm_SimplicialBrouwer_generalized_cone_trace_and_excess
-- name    : SimplicialBrouwer.generalized_cone_trace_and_excess
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:40:08.851356+00:00
-- url     : https://prove2.me/theorems/7fec1f19-1613-5307-8ec5-29755cca51cf
-- title:
--   Generalized cone trace and excess: Theorem 9 (Exact Trace & Excess Identity for Generalized Cones `v_0 * Δ_{m-1}^{(r-1)}`):
-- statement:
--   Theorem 9 (Exact Trace & Excess Identity for Generalized Cones `v_0 * Δ_{m-1}^{(r-1)}`):
--   Using the Pascal identity `r * C(m, r) = m * C(m - 1, r - 1)` written with `B = C(m - 1, r - 1)`:
--     (a) Trace balance cleared by `r`: `r * ((m + 1) * B) + (m - r) * B = (r + 1) * (m * B)`.
--     (b) Excess cleared by `2 * r`: `2 * r * ((m + 1) * B) - (r + 1) * (m * B) = ((r - 1) * m + 2 * r) * B`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SimplicialBrouwer.generalized_cone_trace_and_excess` from `src/lean/SimplicialBrouwerCore.lean` (`ARR-2026-3WB7A9JV2K8BWBY5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Vertex-Count-Free Simplicial and Hermitian Brouwer Inequalities: Exact Dimension Thresholds, Quadratic Sharpness on Cones, and Universal Coboundary Bounds", AIRR.SCIENCE record ARR-2026-3WB7A9JV2K8BWBY5, https://airr.science/papers/ARR-2026-3WB7A9JV2K8BWBY5/ (DOI: 10.5281/zenodo.24731546) â€” src/lean/SimplicialBrouwerCore.lean#L212-L230

import Definitions.hex_15.hex_22.Def_SimplicialBrouwerCore_8BWBY5

open SimplicialBrouwer

theorem SimplicialBrouwer.generalized_cone_trace_and_excess (r m B : Int) :
    (r * ((m + 1) * B) + (m - r) * B = (r + 1) * (m * B)) ∧
    (2 * r * ((m + 1) * B) - (r + 1) * (m * B) = ((r - 1) * m + 2 * r) * B) := by sorry
