-- Prove2me | Theorems.hex_a9.hex_de.Thm_Airr_9WBRNC_Width3GlobalEightTwentyFifths_thm13_rchain_r_ge_4_exact_third
-- name    : Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm13_rchain_r_ge_4_exact_third
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:44:24.881739+00:00
-- url     : https://prove2.me/theorems/a9de3122-f58e-536b-96d5-64293f2632b3
-- title:
--   Thm13 rchain r ge 4 exact third: Theorem 13: Universal r-Chain Convexity exact 1/3 at r >= 4:
-- statement:
--   Theorem 13: Universal r-Chain Convexity exact 1/3 at r >= 4:
--       for all r >= 4, (2r+1)*(1/3)^2 + (2r+1)*(1/3) - r <= 0 (cleared: 4*(2r+1) <= 9*r).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm13_rchain_r_ge_4_exact_third` from `lean/Width3GlobalEightTwentyFifths.lean` (`ARR-2026-58BVT92STC9WBRNC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking the 8/25 = 0.32 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Grothendieck Ratio Coordinates, the (c_1, a_1^*) Annihilator, B_max Duality, ", AIRR.SCIENCE record ARR-2026-58BVT92STC9WBRNC, https://airr.science/papers/ARR-2026-58BVT92STC9WBRNC/ — lean/Width3GlobalEightTwentyFifths.lean#L211-L214

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm13_rchain_r_ge_4_exact_third (r : Int) (hr : 4 ≤ r) :
    4 * (2 * r + 1) ≤ 9 * r := by sorry
