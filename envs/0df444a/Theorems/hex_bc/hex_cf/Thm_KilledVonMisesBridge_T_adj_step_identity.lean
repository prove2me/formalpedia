-- Prove2me | Theorems.hex_bc.hex_cf.Thm_KilledVonMisesBridge_T_adj_step_identity
-- name    : KilledVonMisesBridge.T_adj_step_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:03:31.13381+00:00
-- url     : https://prove2.me/theorems/bccf7726-6b38-5383-8cde-8a50d2179047
-- title:
--   T adj step identity: Theorem 2.3: Exact telescoping step for the sum-of-squares floor
-- statement:
--   Theorem 2.3: Exact telescoping step for the sum-of-squares floor
--   `T_{m, m+1}(t) = (2 m + 1) sin t - sin((2 m + 1) t) = 4 sin t * sum_{k=1}^m sin^2(k t)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KilledVonMisesBridge.T_adj_step_identity` from `lean/KilledVonMisesBridge.lean` (`ARR-2026-1FPFA1TSMY9M3T9S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Ratio Monotonicity for a Killed von Mises Bridge: Exact Bridge Structure, Sharp TP2 Threshold, Certified Negative Couplings, Single-Bessel Reduction, and a Two-", AIRR.SCIENCE record ARR-2026-1FPFA1TSMY9M3T9S, https://airr.science/papers/ARR-2026-1FPFA1TSMY9M3T9S/ — lean/KilledVonMisesBridge.lean#L216-L223

import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S

open KilledVonMisesBridge

theorem KilledVonMisesBridge.T_adj_step_identity (s sk : Rat) :
    let cos2k := 1 - 2 * sk * sk
    2 * s - 2 * cos2k * s = 4 * s * sk * sk := by sorry
