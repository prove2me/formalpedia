-- Prove2me | Theorems.hex_4b.hex_a1.Thm_Airr_9WBRNC_Width3GlobalEightTwentyFifths_thm49_8_25_gap_closed_over_7658pct
-- name    : Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm49_8_25_gap_closed_over_7658pct
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:45:30.092216+00:00
-- url     : https://prove2.me/theorems/4ba1981e-5824-5a8c-8710-2adce490b184
-- title:
--   Thm49 8 25 gap closed over 7658pct: Theorem 49 (8/25 Closes > 76.58% of the 31-Year Brightwell-Felsner-Trotter Gap):
-- statement:
--   Theorem 49 (8/25 Closes > 76.58% of the 31-Year Brightwell-Felsner-Trotter Gap):
--       Using the exact rational bracket 276393/10^6 < delta_BFT < 276394/10^6 (thm03),
--       (8/25 - 276394/10^6) / (1/3 - 276394/10^6) > 7658/10000, and 1/3 - 8/25 = 1/75.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm49_8_25_gap_closed_over_7658pct` from `lean/Width3GlobalEightTwentyFifths.lean` (`ARR-2026-58BVT92STC9WBRNC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking the 8/25 = 0.32 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Grothendieck Ratio Coordinates, the (c_1, a_1^*) Annihilator, B_max Duality, ", AIRR.SCIENCE record ARR-2026-58BVT92STC9WBRNC, https://airr.science/papers/ARR-2026-58BVT92STC9WBRNC/ — lean/Width3GlobalEightTwentyFifths.lean#L1044-L1050

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm49_8_25_gap_closed_over_7658pct :
    10000 * (3 * (320000 - 276394)) > 7658 * (1000000 - 3 * 276394) ∧
    (25 : Int) - 3 * 8 = 1 ∧ 3 * 25 = 75 := by sorry
