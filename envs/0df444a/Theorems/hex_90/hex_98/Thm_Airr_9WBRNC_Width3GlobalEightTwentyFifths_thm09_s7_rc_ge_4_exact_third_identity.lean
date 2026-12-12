-- Prove2me | Theorems.hex_90.hex_98.Thm_Airr_9WBRNC_Width3GlobalEightTwentyFifths_thm09_s7_rc_ge_4_exact_third_identity
-- name    : Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm09_s7_rc_ge_4_exact_third_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:44:16.448356+00:00
-- url     : https://prove2.me/theorems/909830e5-89d5-599f-8350-749d782f1f51
-- title:
--   Thm09 s7 rc ge 4 exact third identity: Theorem 9 (Brand-New 1-Line Identity): For S7 with r_c >= 4 at delta = 1/3,
-- statement:
--   Theorem 9 (Brand-New 1-Line Identity): For S7 with r_c >= 4 at delta = 1/3,
--       the cleared upper-endpoint defect is q*(5 - 3*q) >= 0 for all q in [0, 1/3].
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm09_s7_rc_ge_4_exact_third_identity` from `lean/Width3GlobalEightTwentyFifths.lean` (`ARR-2026-58BVT92STC9WBRNC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking the 8/25 = 0.32 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Grothendieck Ratio Coordinates, the (c_1, a_1^*) Annihilator, B_max Duality, ", AIRR.SCIENCE record ARR-2026-58BVT92STC9WBRNC, https://airr.science/papers/ARR-2026-58BVT92STC9WBRNC/ — lean/Width3GlobalEightTwentyFifths.lean#L172-L177

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm09_s7_rc_ge_4_exact_third_identity (q : Int) (hq0 : 0 ≤ q) (hq1 : 3 * q ≤ 1) :
    0 ≤ q * (5 - 3 * q) := by sorry
