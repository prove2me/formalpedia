-- Prove2me | Theorems.hex_6b.hex_d3.Thm_ProportionalBipartite_kaa_lower_bound_impossibility
-- name    : ProportionalBipartite.kaa_lower_bound_impossibility
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:38:39.761122+00:00
-- url     : https://prove2.me/theorems/6bd3052c-477a-5243-9ae5-e442a2538469
-- title:
--   Kaa lower bound impossibility: At `k = a >= 2` on `K_{a, a}`, assigning `{0, 1, ..., a-1}` to every vertex of `A`
-- statement:
--   At `k = a >= 2` on `K_{a, a}`, assigning `{0, 1, ..., a-1}` to every vertex of `A`
--     and `{0, a, ..., 2a-2}` to every vertex of `B` gives `eta(0) = 2a` (exact multiplicity 2)
--     and `eta(c) = a` (exact multiplicity 1) for all `a - 1` private colors on each side.
--     Whichever side receives color `0` has only `a - 2` vertices left for its `a - 1` mandatory
--     private colors, impossible!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ProportionalBipartite.kaa_lower_bound_impossibility` from `src/lean/ProportionalBipartiteCore.lean` (`ARR-2026-4ZFPQVH4AF96180M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Equal-2-Valuation Pinch Obstructions and Sharp Alternating-Shift Upper Bounds for the Proportional Choice Number of Complete Bipartite Graphs", AIRR.SCIENCE record ARR-2026-4ZFPQVH4AF96180M, https://airr.science/papers/ARR-2026-4ZFPQVH4AF96180M/ (DOI: 10.5281/zenodo.24731671) â€” src/lean/ProportionalBipartiteCore.lean#L270-L279

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem ProportionalBipartite.kaa_lower_bound_impossibility (a : Nat) (ha : 2 ≤ a) :
    ¬ (a - 1 ≤ a - 2) := by sorry
