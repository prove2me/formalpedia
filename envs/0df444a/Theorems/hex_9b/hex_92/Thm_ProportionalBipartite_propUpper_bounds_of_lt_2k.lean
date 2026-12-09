-- Prove2me | Theorems.hex_9b.hex_92.Thm_ProportionalBipartite_propUpper_bounds_of_lt_2k
-- name    : ProportionalBipartite.propUpper_bounds_of_lt_2k
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:39:56.758116+00:00
-- url     : https://prove2.me/theorems/9b9281a5-34dc-5253-812e-9c42f4068a41
-- title:
--   Prop Upper bounds of lt 2k: Helper: for 1 <= eta < 2k, proportional upper bound lies in {1, 2}
-- statement:
--   Helper: for 1 <= eta < 2k, proportional upper bound lies in {1, 2}.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ProportionalBipartite.propUpper_bounds_of_lt_2k` from `src/lean/ProportionalBipartiteCore.lean` (`ARR-2026-4ZFPQVH4AF96180M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Equal-2-Valuation Pinch Obstructions and Sharp Alternating-Shift Upper Bounds for the Proportional Choice Number of Complete Bipartite Graphs", AIRR.SCIENCE record ARR-2026-4ZFPQVH4AF96180M, https://airr.science/papers/ARR-2026-4ZFPQVH4AF96180M/ (DOI: 10.5281/zenodo.24731671) â€” src/lean/ProportionalBipartiteCore.lean#L41-L52

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem ProportionalBipartite.propUpper_bounds_of_lt_2k {eta k : Nat} (hk : 1 ≤ k) (hpos : 1 ≤ eta) (h : eta < 2 * k) :
    1 ≤ propUpper eta k ∧ propUpper eta k ≤ 2 := by sorry
