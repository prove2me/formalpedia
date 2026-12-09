-- Prove2me | Theorems.hex_a7.hex_55.Thm_SimplicialBrouwer_crossing_root_square_completion
-- name    : SimplicialBrouwer.crossing_root_square_completion
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:39:54.067633+00:00
-- url     : https://prove2.me/theorems/a755aae6-27a7-51f7-a2d8-71ee3b4fa6bf
-- title:
--   Crossing root square completion: Theorem 6 (Exact Crossing Value Square Completion):
-- statement:
--   Theorem 6 (Exact Crossing Value Square Completion):
--   At the crossing root satisfying `2 * r * y^2 = 2 * s * y + k * (k - 1)`,
--   completing the square `(2 * r * y - s)^2 = s^2 + 2 * r * k * (k - 1)` holds identically.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SimplicialBrouwer.crossing_root_square_completion` from `src/lean/SimplicialBrouwerCore.lean` (`ARR-2026-3WB7A9JV2K8BWBY5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Vertex-Count-Free Simplicial and Hermitian Brouwer Inequalities: Exact Dimension Thresholds, Quadratic Sharpness on Cones, and Universal Coboundary Bounds", AIRR.SCIENCE record ARR-2026-3WB7A9JV2K8BWBY5, https://airr.science/papers/ARR-2026-3WB7A9JV2K8BWBY5/ (DOI: 10.5281/zenodo.24731546) â€” src/lean/SimplicialBrouwerCore.lean#L158-L178

import Definitions.hex_15.hex_22.Def_SimplicialBrouwerCore_8BWBY5

open SimplicialBrouwer

theorem SimplicialBrouwer.crossing_root_square_completion (r y s k : Int)
    (hroot : 2 * r * (y * y) = 2 * s * y + k * (k - 1)) :
    (2 * r * y - s) * (2 * r * y - s) = s * s + 2 * r * (k * (k - 1)) := by sorry
