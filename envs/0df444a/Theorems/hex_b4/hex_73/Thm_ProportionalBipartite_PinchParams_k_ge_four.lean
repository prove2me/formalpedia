-- Prove2me | Theorems.hex_b4.hex_73.Thm_ProportionalBipartite_PinchParams_k_ge_four
-- name    : ProportionalBipartite.PinchParams.k_ge_four
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:40:33.033595+00:00
-- url     : https://prove2.me/theorems/b473817f-a751-53fd-be87-8e7fef418b36
-- title:
--   K ge four (ARR-2026-4ZFPQVH4AF96180M)
-- statement:
--   Formalized theorem `ProportionalBipartite.PinchParams.k_ge_four` from **Equal-2-Valuation Pinch Obstructions and Sharp Alternating-Shift Upper Bounds for the Proportional Choice Number of Complete Bipartite Graphs** (`ARR-2026-4ZFPQVH4AF96180M`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ProportionalBipartiteCore.lean` (`ARR-2026-4ZFPQVH4AF96180M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Equal-2-Valuation Pinch Obstructions and Sharp Alternating-Shift Upper Bounds for the Proportional Choice Number of Complete Bipartite Graphs", AIRR.SCIENCE record ARR-2026-4ZFPQVH4AF96180M, https://airr.science/papers/ARR-2026-4ZFPQVH4AF96180M/ (DOI: 10.5281/zenodo.24731671) â€” src/lean/ProportionalBipartiteCore.lean#L162-L166

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem ProportionalBipartite.PinchParams.k_ge_four (P : PinchParams) : 4 ≤ P.k := by sorry
