-- Prove2me | Theorems.hex_be.hex_d2.Thm_Airr_9WBRNC_Width3GlobalEightTwentyFifths_thm61_stanley_sandwich_partition
-- name    : Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm61_stanley_sandwich_partition
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:46:37.419543+00:00
-- url     : https://prove2.me/theorems/bed20ae0-aee7-537c-a874-d56f7f3ad237
-- title:
--   Thm61 stanley sandwich partition: Theorem 61 (Stanley Sandwich Partition & Sharper 3-Term Geometric Tail):
-- statement:
--   Theorem 61 (Stanley Sandwich Partition & Sharper 3-Term Geometric Tail):
--       From exact partition p_b0a0 + p_a1b0 + p_mid = S with p_b0a0 <= d and p_a1b0 <= d:
--       p_mid >= S - 2*d; and if p_mid <= r0 + r1 + tail with (r1 - r2)*tail <= r1*r2 and r2 < r1,
--       then (S - 2*d - r0 - r1)*(r1 - r2) <= r1*r2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm61_stanley_sandwich_partition` from `lean/Width3GlobalEightTwentyFifths.lean` (`ARR-2026-58BVT92STC9WBRNC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking the 8/25 = 0.32 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Grothendieck Ratio Coordinates, the (c_1, a_1^*) Annihilator, B_max Duality, ", AIRR.SCIENCE record ARR-2026-58BVT92STC9WBRNC, https://airr.science/papers/ARR-2026-58BVT92STC9WBRNC/ — lean/Width3GlobalEightTwentyFifths.lean#L1347-L1362

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm61_stanley_sandwich_partition (S d p_b0a0 p_a1b0 p_mid r0 r1 r2 tail : Int)
    (hpart : p_b0a0 + p_a1b0 + p_mid = S) (hd1 : p_b0a0 ≤ d) (hd2 : p_a1b0 ≤ d)
    (hsum : p_mid ≤ r0 + r1 + tail) (hr : r2 < r1) (htail : (r1 - r2) * tail ≤ r1 * r2) :
    S - 2 * d ≤ p_mid ∧ (S - 2 * d - r0 - r1) * (r1 - r2) ≤ r1 * r2 := by sorry
