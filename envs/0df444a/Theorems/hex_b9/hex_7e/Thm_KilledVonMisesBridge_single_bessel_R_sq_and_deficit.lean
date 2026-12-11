-- Prove2me | Theorems.hex_b9.hex_7e.Thm_KilledVonMisesBridge_single_bessel_R_sq_and_deficit
-- name    : KilledVonMisesBridge.single_bessel_R_sq_and_deficit
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:03:37.287388+00:00
-- url     : https://prove2.me/theorems/b97e55d8-3b05-5076-938e-486fb7dadbdd
-- title:
--   Single bessel R sq and deficit: Theorem 3.1: Exact `(P, Q)` form of `R^2` and sum-of-two-squares saddle deficit
-- statement:
--   Theorem 3.1: Exact `(P, Q)` form of `R^2` and sum-of-two-squares saddle deficit.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KilledVonMisesBridge.single_bessel_R_sq_and_deficit` from `lean/KilledVonMisesBridge.lean` (`ARR-2026-1FPFA1TSMY9M3T9S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Ratio Monotonicity for a Killed von Mises Bridge: Exact Bridge Structure, Sharp TP2 Threshold, Certified Negative Couplings, Single-Bessel Reduction, and a Two-", AIRR.SCIENCE record ARR-2026-1FPFA1TSMY9M3T9S, https://airr.science/papers/ARR-2026-1FPFA1TSMY9M3T9S/ — lean/KilledVonMisesBridge.lean#L227-L241

import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S

open KilledVonMisesBridge

theorem KilledVonMisesBridge.single_bessel_R_sq_and_deficit (c0 s0 cs ss Q : Rat)
    (hc0 : c0 * c0 + s0 * s0 = 1)
    (hcs : cs * cs + ss * ss = 1) :
    let c1 := c0 * cs - s0 * ss
    let c2 := c0 * cs + s0 * ss
    let ca := 1 - 2 * Q
    let P := ss * ss
    let R2 := c1 * c1 + c2 * c2 + 2 * c1 * c2 * ca
    c1 * c2 = c0 * c0 - P ∧
    R2 = 4 * (c0 * c0 * (1 - P - Q) + P * Q) ∧
    4 * c0 * c0 - R2 = 4 * c0 * c0 * P + 4 * (c1 * c2) * Q := by sorry
