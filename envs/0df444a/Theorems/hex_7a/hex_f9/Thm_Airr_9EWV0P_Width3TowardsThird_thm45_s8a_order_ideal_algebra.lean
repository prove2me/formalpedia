-- Prove2me | Theorems.hex_7a.hex_f9.Thm_Airr_9EWV0P_Width3TowardsThird_thm45_s8a_order_ideal_algebra
-- name    : Airr_9EWV0P.Width3TowardsThird.thm45_s8a_order_ideal_algebra
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:25:42.207912+00:00
-- url     : https://prove2.me/theorems/7af90f00-80bb-56a6-8764-e012b85514d4
-- title:
--   Thm45 s8a order ideal algebra: Theorem 45 (Exact S8a Order-Ideal Removal Algebra):
-- statement:
--   Theorem 45 (Exact S8a Order-Ideal Removal Algebra):
--       (1-q)*qbc + (q - (1-q)*z)*y + (1-q)*(y + qbc) = y + (1-q)*(2*qbc - z*y).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9EWV0P.Width3TowardsThird.thm45_s8a_order_ideal_algebra` from `lean/Width3TowardsThird.lean` (`ARR-2026-068GXSW5JW9EWV0P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Proving Kislitsyn's Exact 1/3-2/3 Conjecture Across Eight of Eleven Width-3 Regimes and Breaking the 31/100 Barrier via the c_1-Blocking Dichotomy and Telescopi", AIRR.SCIENCE record ARR-2026-068GXSW5JW9EWV0P, https://airr.science/papers/ARR-2026-068GXSW5JW9EWV0P/ — lean/Width3TowardsThird.lean#L886-L901

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem Airr_9EWV0P.Width3TowardsThird.thm45_s8a_order_ideal_algebra (q z y qbc : Int) :
    (1 - q) * qbc + (q - (1 - q) * z) * y + (1 - q) * (y + qbc)
    = y + (1 - q) * (2 * qbc - z * y) := by sorry
