-- Prove2me | Theorems.hex_79.hex_5d.Thm_SimplicialBrouwer_facet_incidence_identity
-- name    : SimplicialBrouwer.facet_incidence_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:39:19.980983+00:00
-- url     : https://prove2.me/theorems/795d42d2-d3a2-5d0c-a319-1fc1fa81bcfc
-- title:
--   Facet incidence identity: Theorem 1 (Pointwise Facet-Incidence Identity and Bound):
-- statement:
--   Theorem 1 (Pointwise Facet-Incidence Identity and Bound):
--   For EVERY integer `c`, `2 + c * (c - 1) - 2 * c = (c - 1) * (c - 2) ≥ 0`.
--   Equality holds if and only if `c ∈ {1, 2}`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SimplicialBrouwer.facet_incidence_identity` from `src/lean/SimplicialBrouwerCore.lean` (`ARR-2026-3WB7A9JV2K8BWBY5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Vertex-Count-Free Simplicial and Hermitian Brouwer Inequalities: Exact Dimension Thresholds, Quadratic Sharpness on Cones, and Universal Coboundary Bounds", AIRR.SCIENCE record ARR-2026-3WB7A9JV2K8BWBY5, https://airr.science/papers/ARR-2026-3WB7A9JV2K8BWBY5/ (DOI: 10.5281/zenodo.24731546) â€” src/lean/SimplicialBrouwerCore.lean#L26-L41

import Definitions.hex_15.hex_22.Def_SimplicialBrouwerCore_8BWBY5

open SimplicialBrouwer

theorem SimplicialBrouwer.facet_incidence_identity (c : Int) :
    2 + twoChoose2 c - 2 * c = (c - 1) * (c - 2) := by sorry
