-- Prove2me | Theorems.hex_ac.hex_3d.Thm_ProportionalBipartite_propBounds_exact_2k
-- name    : ProportionalBipartite.propBounds_exact_2k
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:40:08.369393+00:00
-- url     : https://prove2.me/theorems/ac3d4698-8204-5d2f-aa28-4fd141099a3f
-- title:
--   Prop Bounds exact 2k: Exact [2, 2] proportional bounds when eta = 2k (k >= 1)
-- statement:
--   Exact [2, 2] proportional bounds when eta = 2k (k >= 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ProportionalBipartite.propBounds_exact_2k` from `src/lean/ProportionalBipartiteCore.lean` (`ARR-2026-4ZFPQVH4AF96180M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Equal-2-Valuation Pinch Obstructions and Sharp Alternating-Shift Upper Bounds for the Proportional Choice Number of Complete Bipartite Graphs", AIRR.SCIENCE record ARR-2026-4ZFPQVH4AF96180M, https://airr.science/papers/ARR-2026-4ZFPQVH4AF96180M/ (DOI: 10.5281/zenodo.24731671) â€” src/lean/ProportionalBipartiteCore.lean#L70-L86

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem ProportionalBipartite.propBounds_exact_2k {k : Nat} (hk : 1 ≤ k) :
    propLower (2 * k) k = 2 ∧ propUpper (2 * k) k = 2 := by sorry
