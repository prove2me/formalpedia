-- Prove2me | Theorems.hex_78.hex_fa.Thm_ProportionalBipartite_PinchParams_pow2_ge_two
-- name    : ProportionalBipartite.PinchParams.pow2_ge_two
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:38:07.636167+00:00
-- url     : https://prove2.me/theorems/78face34-2e7f-5355-8f46-37942eb77b6f
-- title:
--   Pow2 ge two (ARR-2026-4ZFPQVH4AF96180M)
-- statement:
--   Formalized theorem `ProportionalBipartite.PinchParams.pow2_ge_two` from **Equal-2-Valuation Pinch Obstructions and Sharp Alternating-Shift Upper Bounds for the Proportional Choice Number of Complete Bipartite Graphs** (`ARR-2026-4ZFPQVH4AF96180M`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ProportionalBipartiteCore.lean` (`ARR-2026-4ZFPQVH4AF96180M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Equal-2-Valuation Pinch Obstructions and Sharp Alternating-Shift Upper Bounds for the Proportional Choice Number of Complete Bipartite Graphs", AIRR.SCIENCE record ARR-2026-4ZFPQVH4AF96180M, https://airr.science/papers/ARR-2026-4ZFPQVH4AF96180M/ (DOI: 10.5281/zenodo.24731671) â€” src/lean/ProportionalBipartiteCore.lean#L137-L141

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem ProportionalBipartite.PinchParams.pow2_ge_two (P : PinchParams) : 2 ≤ P.pow2 := by sorry
