-- Prove2me | Theorems.hex_8a.hex_e6.Thm_Airr_9WBRNC_Width3GlobalEightTwentyFifths_thm66_chain_termination_exact_third
-- name    : Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm66_chain_termination_exact_third
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:47:06.740008+00:00
-- url     : https://prove2.me/theorems/8ae6e45f-73eb-54cd-8925-372564cf2c27
-- title:
--   Thm66 chain termination exact third: Theorem 66 (Exact 1/3 Chain Termination for Regime 2 and Regime 3):
-- statement:
--   Theorem 66 (Exact 1/3 Chain Termination for Regime 2 and Regime 3):
--       (1) For any r >= 2, if (r + 1)*S > r*D and 3*d <= D (i.e. d <= 1/3), then S > 2*d.
--       (2) For r = 1, for any y = yn/D with D <= 6*yn and 3*yn <= D, 9*yn*(D - 2*yn) >= D^2
--           (exact factorization (D - 3*yn)*(6*yn - D) >= 0), giving 1/2 + 3*y*(1/2 - y) >= 2/3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm66_chain_termination_exact_third` from `lean/Width3GlobalEightTwentyFifths.lean` (`ARR-2026-58BVT92STC9WBRNC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking the 8/25 = 0.32 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Grothendieck Ratio Coordinates, the (c_1, a_1^*) Annihilator, B_max Duality, ", AIRR.SCIENCE record ARR-2026-58BVT92STC9WBRNC, https://airr.science/papers/ARR-2026-58BVT92STC9WBRNC/ — lean/Width3GlobalEightTwentyFifths.lean#L1684-L1726

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm66_chain_termination_exact_third :
    (∀ r S D d : Int, 2 ≤ r → 0 < D → 3 * d ≤ D → r * D < (r + 1) * S → 2 * d < S) ∧
    (∀ D yn : Int, D ≤ 6 * yn → 3 * yn ≤ D → D * D ≤ 9 * yn * (D - 2 * yn)) := by sorry
