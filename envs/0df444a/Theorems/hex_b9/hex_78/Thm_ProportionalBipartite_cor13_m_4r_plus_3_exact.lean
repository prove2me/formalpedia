-- Prove2me | Theorems.hex_b9.hex_78.Thm_ProportionalBipartite_cor13_m_4r_plus_3_exact
-- name    : ProportionalBipartite.cor13_m_4r_plus_3_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:39:44.336219+00:00
-- url     : https://prove2.me/theorems/b978da4e-1640-5078-a02a-4cdabf67e1d4
-- title:
--   Cor13 m 4r plus 3 exact: For `m = 4r + 3`, HMSS lower bound `1 + ceil(m/2)` equals `2 + floor(m/2)`
-- statement:
--   For `m = 4r + 3`, HMSS lower bound `1 + ceil(m/2)` equals `2 + floor(m/2)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ProportionalBipartite.cor13_m_4r_plus_3_exact` from `src/lean/ProportionalBipartiteCore.lean` (`ARR-2026-4ZFPQVH4AF96180M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Equal-2-Valuation Pinch Obstructions and Sharp Alternating-Shift Upper Bounds for the Proportional Choice Number of Complete Bipartite Graphs", AIRR.SCIENCE record ARR-2026-4ZFPQVH4AF96180M, https://airr.science/papers/ARR-2026-4ZFPQVH4AF96180M/ (DOI: 10.5281/zenodo.24731671) â€” src/lean/ProportionalBipartiteCore.lean#L379-L382

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem ProportionalBipartite.cor13_m_4r_plus_3_exact (r : Nat) :
    1 + ((4 * r + 3) + 1) / 2 = 2 + (4 * r + 3) / 2 := by sorry
