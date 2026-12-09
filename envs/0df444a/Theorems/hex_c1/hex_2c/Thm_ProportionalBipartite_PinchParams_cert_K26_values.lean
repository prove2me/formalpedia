-- Prove2me | Theorems.hex_c1.hex_2c.Thm_ProportionalBipartite_PinchParams_cert_K26_values
-- name    : ProportionalBipartite.PinchParams.cert_K26_values
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:38:24.51392+00:00
-- url     : https://prove2.me/theorems/c12ce685-14a0-526e-a71c-8eebc29a7892
-- title:
--   Cert K26 values (ARR-2026-4ZFPQVH4AF96180M)
-- statement:
--   Formalized theorem `ProportionalBipartite.PinchParams.cert_K26_values` from **Equal-2-Valuation Pinch Obstructions and Sharp Alternating-Shift Upper Bounds for the Proportional Choice Number of Complete Bipartite Graphs** (`ARR-2026-4ZFPQVH4AF96180M`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ProportionalBipartiteCore.lean` (`ARR-2026-4ZFPQVH4AF96180M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Equal-2-Valuation Pinch Obstructions and Sharp Alternating-Shift Upper Bounds for the Proportional Choice Number of Complete Bipartite Graphs", AIRR.SCIENCE record ARR-2026-4ZFPQVH4AF96180M, https://airr.science/papers/ARR-2026-4ZFPQVH4AF96180M/ (DOI: 10.5281/zenodo.24731671) â€” src/lean/ProportionalBipartiteCore.lean#L249-L252

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem ProportionalBipartite.PinchParams.cert_K26_values :
    K26Params.a = 2 ∧ K26Params.b = 6 ∧ K26Params.k = 4 ∧
    K26Params.q = 2 ∧ K26Params.j0 = 1 ∧ K26Params.p = 3 := by sorry
