-- Prove2me | Theorems.hex_97.hex_4d.Thm_KilledVonMisesBridge_riccati_barrier_identity
-- name    : KilledVonMisesBridge.riccati_barrier_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:02:31.09812+00:00
-- url     : https://prove2.me/theorems/974d127c-3800-5027-99bd-ca154a6c6d29
-- title:
--   Riccati barrier identity: Theorem 1.3: Riccati barrier calibration identity
-- statement:
--   Theorem 1.3: Riccati barrier calibration identity.
--   For any `x != 0`, `a, r, U` with `r^2 = a^2 + x^2` and `U (a + r) = x`,
--   we have `x (1 - U^2) = 2 a U`, equivalently `1 - (2 a / x) U - U^2 = 0`
--   and `1 / U - U = 2 a / x`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KilledVonMisesBridge.riccati_barrier_identity` from `lean/KilledVonMisesBridge.lean` (`ARR-2026-1FPFA1TSMY9M3T9S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Ratio Monotonicity for a Killed von Mises Bridge: Exact Bridge Structure, Sharp TP2 Threshold, Certified Negative Couplings, Single-Bessel Reduction, and a Two-", AIRR.SCIENCE record ARR-2026-1FPFA1TSMY9M3T9S, https://airr.science/papers/ARR-2026-1FPFA1TSMY9M3T9S/ — lean/KilledVonMisesBridge.lean#L86-L109

import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S

open KilledVonMisesBridge

theorem KilledVonMisesBridge.riccati_barrier_identity (x a r U : Rat)
    (hr : r * r = a * a + x * x)
    (hU : U * (a + r) = x)
    (hx : x ≠ 0) :
    x * (1 - U * U) = 2 * a * U := by sorry
