-- Prove2me | Theorems.hex_55.hex_79.Thm_Airr_9EWV0P_Width3TowardsThird_thm13_rchain_r_ge_4_exact_third
-- name    : Airr_9EWV0P.Width3TowardsThird.thm13_rchain_r_ge_4_exact_third
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:23:09.432706+00:00
-- url     : https://prove2.me/theorems/55791ab7-3f65-57c5-96b0-c994521fefc7
-- title:
--   Thm13 rchain r ge 4 exact third: Theorem 13: Universal r-Chain Convexity exact 1/3 at r >= 4:
-- statement:
--   Theorem 13: Universal r-Chain Convexity exact 1/3 at r >= 4:
--       for all r >= 4, (2r+1)*(1/3)^2 + (2r+1)*(1/3) - r <= 0 (cleared: 4*(2r+1) <= 9*r).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9EWV0P.Width3TowardsThird.thm13_rchain_r_ge_4_exact_third` from `lean/Width3TowardsThird.lean` (`ARR-2026-068GXSW5JW9EWV0P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Proving Kislitsyn's Exact 1/3-2/3 Conjecture Across Eight of Eleven Width-3 Regimes and Breaking the 31/100 Barrier via the c_1-Blocking Dichotomy and Telescopi", AIRR.SCIENCE record ARR-2026-068GXSW5JW9EWV0P, https://airr.science/papers/ARR-2026-068GXSW5JW9EWV0P/ — lean/Width3TowardsThird.lean#L209-L212

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem Airr_9EWV0P.Width3TowardsThird.thm13_rchain_r_ge_4_exact_third (r : Int) (hr : 4 ≤ r) :
    4 * (2 * r + 1) ≤ 9 * r := by sorry
