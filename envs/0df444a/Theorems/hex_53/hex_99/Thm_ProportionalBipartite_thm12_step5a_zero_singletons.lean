-- Prove2me | Theorems.hex_53.hex_99.Thm_ProportionalBipartite_thm12_step5a_zero_singletons
-- name    : ProportionalBipartite.thm12_step5a_zero_singletons
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:39:10.658934+00:00
-- url     : https://prove2.me/theorems/5399c79f-0680-5079-875e-d9e1726c047d
-- title:
--   Thm12 step5a zero singletons: Step 5a (`s_1 = 0` Contradiction):
-- statement:
--   Step 5a (`s_1 = 0` Contradiction):
--     If every color in `L(u_1) \ C_A` (size `k - a_1`) has size 2 inside `B \ {w_1}`
--     (size `2k - 4`), then `a_1 = 2` and `B \ {w_1}` uses only `k - 2` distinct colors,
--     contradicting `|L(u_2) \ {c_2}| = k - 1 <= |f(B \ {w_1})|`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ProportionalBipartite.thm12_step5a_zero_singletons` from `src/lean/ProportionalBipartiteCore.lean` (`ARR-2026-4ZFPQVH4AF96180M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Equal-2-Valuation Pinch Obstructions and Sharp Alternating-Shift Upper Bounds for the Proportional Choice Number of Complete Bipartite Graphs", AIRR.SCIENCE record ARR-2026-4ZFPQVH4AF96180M, https://airr.science/papers/ARR-2026-4ZFPQVH4AF96180M/ (DOI: 10.5281/zenodo.24731671) â€” src/lean/ProportionalBipartiteCore.lean#L326-L338

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem ProportionalBipartite.thm12_step5a_zero_singletons (k a1 c_distinct : Nat)
    (hk : 3 ≤ k)
    (ha1 : a1 ≤ 2)
    (h_pairs : 2 * (k - a1) ≤ 2 * k - 4)
    (h_max_colors : c_distinct ≤ (k - a1) + ((2 * k - 4) - 2 * (k - a1)))
    (h_u2_need : k - 1 ≤ c_distinct) : False := by sorry
