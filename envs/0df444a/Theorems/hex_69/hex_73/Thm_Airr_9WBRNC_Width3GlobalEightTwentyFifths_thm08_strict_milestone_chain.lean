-- Prove2me | Theorems.hex_69.hex_73.Thm_Airr_9WBRNC_Width3GlobalEightTwentyFifths_thm08_strict_milestone_chain
-- name    : Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm08_strict_milestone_chain
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:44:04.931353+00:00
-- url     : https://prove2.me/theorems/697393f8-b7af-5cdd-9a96-5f536a344a23
-- title:
--   Thm08 strict milestone chain: Theorem 8: Strict ordering chain Kahn-Saks < BFT < Cycle #6 < Cycle #7 < 31/100 < 8/25 < 1/3
-- statement:
--   Theorem 8: Strict ordering chain Kahn-Saks < BFT < Cycle #6 < Cycle #7 < 31/100 < 8/25 < 1/3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm08_strict_milestone_chain` from `lean/Width3GlobalEightTwentyFifths.lean` (`ARR-2026-58BVT92STC9WBRNC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking the 8/25 = 0.32 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Grothendieck Ratio Coordinates, the (c_1, a_1^*) Annihilator, B_max Duality, ", AIRR.SCIENCE record ARR-2026-58BVT92STC9WBRNC, https://airr.science/papers/ARR-2026-58BVT92STC9WBRNC/ — lean/Width3GlobalEightTwentyFifths.lean#L162-L166

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm08_strict_milestone_chain :
    dKS < dBFTLo ∧ dBFTLo < dBFTHi ∧ dBFTHi < dC6CubicHi ∧
    dC6CubicHi < dC7Cert ∧ dC7Cert < dC7Deg9Hi ∧ dC7Deg9Hi < d31 ∧
    d31 < d32 ∧ d32 < dThird := by sorry
