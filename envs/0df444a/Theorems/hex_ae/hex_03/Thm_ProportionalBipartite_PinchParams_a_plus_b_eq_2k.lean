-- Prove2me | Theorems.hex_ae.hex_03.Thm_ProportionalBipartite_PinchParams_a_plus_b_eq_2k
-- name    : ProportionalBipartite.PinchParams.a_plus_b_eq_2k
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:38:16.086129+00:00
-- url     : https://prove2.me/theorems/ae03840b-b14e-5d25-89a7-9c248df0260c
-- title:
--   A plus b eq 2k (ARR-2026-4ZFPQVH4AF96180M)
-- statement:
--   Formalized theorem `ProportionalBipartite.PinchParams.a_plus_b_eq_2k` from **Equal-2-Valuation Pinch Obstructions and Sharp Alternating-Shift Upper Bounds for the Proportional Choice Number of Complete Bipartite Graphs** (`ARR-2026-4ZFPQVH4AF96180M`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ProportionalBipartiteCore.lean` (`ARR-2026-4ZFPQVH4AF96180M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Equal-2-Valuation Pinch Obstructions and Sharp Alternating-Shift Upper Bounds for the Proportional Choice Number of Complete Bipartite Graphs", AIRR.SCIENCE record ARR-2026-4ZFPQVH4AF96180M, https://airr.science/papers/ARR-2026-4ZFPQVH4AF96180M/ (DOI: 10.5281/zenodo.24731671) â€” src/lean/ProportionalBipartiteCore.lean#L149-L154

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem ProportionalBipartite.PinchParams.a_plus_b_eq_2k (P : PinchParams) : P.a + P.b = 2 * P.k := by sorry
