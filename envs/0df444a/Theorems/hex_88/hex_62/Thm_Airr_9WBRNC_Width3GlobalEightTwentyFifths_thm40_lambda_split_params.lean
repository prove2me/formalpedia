-- Prove2me | Theorems.hex_88.hex_62.Thm_Airr_9WBRNC_Width3GlobalEightTwentyFifths_thm40_lambda_split_params
-- name    : Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm40_lambda_split_params
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:44:44.602418+00:00
-- url     : https://prove2.me/theorems/8862d55a-2831-58fd-8e4b-6df12b659cb0
-- title:
--   Thm40 lambda split params: Theorem 40 (Exact S5-2.2(ii) Quotient-Field Check: 1 - 21/50 = 29/50, 21+29=50)
-- statement:
--   Theorem 40 (Exact S5-2.2(ii) Quotient-Field Check: 1 - 21/50 = 29/50, 21+29=50).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm40_lambda_split_params` from `lean/Width3GlobalEightTwentyFifths.lean` (`ARR-2026-58BVT92STC9WBRNC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking the 8/25 = 0.32 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Grothendieck Ratio Coordinates, the (c_1, a_1^*) Annihilator, B_max Duality, ", AIRR.SCIENCE record ARR-2026-58BVT92STC9WBRNC, https://airr.science/papers/ARR-2026-58BVT92STC9WBRNC/ — lean/Width3GlobalEightTwentyFifths.lean#L789-L791

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm40_lambda_split_params :
    (21 : Int) + 29 = 50 ∧ 0 < (21 : Int) ∧ 0 < (29 : Int) := by sorry
