-- Prove2me | Theorems.hex_a9.hex_ed.Thm_Airr_9EWV0P_Width3TowardsThird_thm32_bernstein_1d_nonneg
-- name    : Airr_9EWV0P.Width3TowardsThird.thm32_bernstein_1d_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:26:06.221155+00:00
-- url     : https://prove2.me/theorems/a9ed4eb5-0288-5904-a1eb-b8853776f576
-- title:
--   Thm32 bernstein 1d nonneg: Theorem 32: Every 1D Bernstein basis polynomial C(d,k) * u^k * (S-u)^(d-k) is >= 0 on [0, S]
-- statement:
--   Theorem 32: Every 1D Bernstein basis polynomial C(d,k) * u^k * (S-u)^(d-k) is >= 0 on [0, S].
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9EWV0P.Width3TowardsThird.thm32_bernstein_1d_nonneg` from `lean/Width3TowardsThird.lean` (`ARR-2026-068GXSW5JW9EWV0P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Proving Kislitsyn's Exact 1/3-2/3 Conjecture Across Eight of Eleven Width-3 Regimes and Breaking the 31/100 Barrier via the c_1-Blocking Dichotomy and Telescopi", AIRR.SCIENCE record ARR-2026-068GXSW5JW9EWV0P, https://airr.science/papers/ARR-2026-068GXSW5JW9EWV0P/ — lean/Width3TowardsThird.lean#L563-L567

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem Airr_9EWV0P.Width3TowardsThird.thm32_bernstein_1d_nonneg (c u S : Int) (k r : Nat)
    (hc : 0 ≤ c) (hu0 : 0 ≤ u) (huS : u ≤ S) :
    0 ≤ c * (u ^ k * (S - u) ^ r) := by sorry
