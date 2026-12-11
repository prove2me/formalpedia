-- Prove2me | Theorems.hex_bb.hex_be.Thm_Airr_9EWV0P_Width3TowardsThird_thm27_monotone_in_S
-- name    : Airr_9EWV0P.Width3TowardsThird.thm27_monotone_in_S
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:24:05.465819+00:00
-- url     : https://prove2.me/theorems/bbbe60dc-b1f0-524f-b1ce-8720fcda9ca7
-- title:
--   Thm27 monotone in S: Theorem 27 (Monotonicity of F1(lam*S) and F2((1-lam)*S) in S >= 0):
-- statement:
--   Theorem 27 (Monotonicity of F1(lam*S) and F2((1-lam)*S) in S >= 0):
--       For S_lo <= S with 0 <= S_lo and positive coefficients c1, c2 >= 0,
--       c1 * S_lo + c2 * S_lo^2 <= c1 * S + c2 * S^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9EWV0P.Width3TowardsThird.thm27_monotone_in_S` from `lean/Width3TowardsThird.lean` (`ARR-2026-068GXSW5JW9EWV0P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Proving Kislitsyn's Exact 1/3-2/3 Conjecture Across Eight of Eleven Width-3 Regimes and Breaking the 31/100 Barrier via the c_1-Blocking Dichotomy and Telescopi", AIRR.SCIENCE record ARR-2026-068GXSW5JW9EWV0P, https://airr.science/papers/ARR-2026-068GXSW5JW9EWV0P/ — lean/Width3TowardsThird.lean#L518-L529

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem Airr_9EWV0P.Width3TowardsThird.thm27_monotone_in_S (c1 c2 S_lo S : Int)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (h0 : 0 ≤ S_lo) (hS : S_lo ≤ S) :
    c1 * S_lo + c2 * (S_lo * S_lo) ≤ c1 * S + c2 * (S * S) := by sorry
