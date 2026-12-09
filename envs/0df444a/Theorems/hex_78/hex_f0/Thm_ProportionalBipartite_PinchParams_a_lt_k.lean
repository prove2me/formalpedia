-- Prove2me | Theorems.hex_78.hex_f0.Thm_ProportionalBipartite_PinchParams_a_lt_k
-- name    : ProportionalBipartite.PinchParams.a_lt_k
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:40:26.622819+00:00
-- url     : https://prove2.me/theorems/78f04566-b60d-5e80-9bd6-8e667ce38f19
-- title:
--   A lt k (ARR-2026-4ZFPQVH4AF96180M)
-- statement:
--   Formalized theorem `ProportionalBipartite.PinchParams.a_lt_k` from **Equal-2-Valuation Pinch Obstructions and Sharp Alternating-Shift Upper Bounds for the Proportional Choice Number of Complete Bipartite Graphs** (`ARR-2026-4ZFPQVH4AF96180M`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ProportionalBipartiteCore.lean` (`ARR-2026-4ZFPQVH4AF96180M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Equal-2-Valuation Pinch Obstructions and Sharp Alternating-Shift Upper Bounds for the Proportional Choice Number of Complete Bipartite Graphs", AIRR.SCIENCE record ARR-2026-4ZFPQVH4AF96180M, https://airr.science/papers/ARR-2026-4ZFPQVH4AF96180M/ (DOI: 10.5281/zenodo.24731671) â€” src/lean/ProportionalBipartiteCore.lean#L156-L160

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem ProportionalBipartite.PinchParams.a_lt_k (P : PinchParams) : P.a < P.k := by sorry
