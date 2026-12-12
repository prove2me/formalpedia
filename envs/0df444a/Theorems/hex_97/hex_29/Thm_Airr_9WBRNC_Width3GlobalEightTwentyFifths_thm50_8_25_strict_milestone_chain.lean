-- Prove2me | Theorems.hex_97.hex_29.Thm_Airr_9WBRNC_Width3GlobalEightTwentyFifths_thm50_8_25_strict_milestone_chain
-- name    : Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm50_8_25_strict_milestone_chain
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:45:41.765754+00:00
-- url     : https://prove2.me/theorems/9729e368-21b7-533a-8892-3e79fd0c20ed
-- title:
--   Thm50 8 25 strict milestone chain: Theorem 50 (Strict Historical Milestone Chain 1984 -> Cycle #9):
-- statement:
--   Theorem 50 (Strict Historical Milestone Chain 1984 -> Cycle #9):
--       3/11 < 276393/10^6 < 29816/10^5 < 15221/50000 < 31/100 < 6/19 < 8/25 < 1/3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm50_8_25_strict_milestone_chain` from `lean/Width3GlobalEightTwentyFifths.lean` (`ARR-2026-58BVT92STC9WBRNC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking the 8/25 = 0.32 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Grothendieck Ratio Coordinates, the (c_1, a_1^*) Annihilator, B_max Duality, ", AIRR.SCIENCE record ARR-2026-58BVT92STC9WBRNC, https://airr.science/papers/ARR-2026-58BVT92STC9WBRNC/ — lean/Width3GlobalEightTwentyFifths.lean#L1052-L1062

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm50_8_25_strict_milestone_chain :
    3 * 1000000 < 11 * 276393 ∧
    276394 * 100000 < 29816 * 1000000 ∧
    29816 * 50000 < 15221 * 100000 ∧
    15221 * 100 < 31 * 50000 ∧
    31 * 19 < 6 * 100 ∧
    6 * 25 < 8 * 19 ∧
    8 * 3 < 25 := by sorry
