-- Prove2me | Theorems.hex_92.hex_ba.Thm_ProportionalBipartite_PinchParams_pinch_boundary
-- name    : ProportionalBipartite.PinchParams.pinch_boundary
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:40:51.57914+00:00
-- url     : https://prove2.me/theorems/92ba84d9-5321-5ad9-bc59-7b953ab1f839
-- title:
--   Pinch boundary: Exact pinch boundary identity `2 * (q - j0) + p = b - 1`
-- statement:
--   Exact pinch boundary identity `2 * (q - j0) + p = b - 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ProportionalBipartite.PinchParams.pinch_boundary` from `src/lean/ProportionalBipartiteCore.lean` (`ARR-2026-4ZFPQVH4AF96180M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Equal-2-Valuation Pinch Obstructions and Sharp Alternating-Shift Upper Bounds for the Proportional Choice Number of Complete Bipartite Graphs", AIRR.SCIENCE record ARR-2026-4ZFPQVH4AF96180M, https://airr.science/papers/ARR-2026-4ZFPQVH4AF96180M/ (DOI: 10.5281/zenodo.24731671) â€” src/lean/ProportionalBipartiteCore.lean#L206-L217

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem ProportionalBipartite.PinchParams.pinch_boundary (P : PinchParams) : 2 * (P.q - P.j0) + P.p = P.b - 1 := by sorry
