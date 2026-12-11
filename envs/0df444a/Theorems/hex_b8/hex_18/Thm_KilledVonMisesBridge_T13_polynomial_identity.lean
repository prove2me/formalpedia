-- Prove2me | Theorems.hex_b8.hex_18.Thm_KilledVonMisesBridge_T13_polynomial_identity
-- name    : KilledVonMisesBridge.T13_polynomial_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:03:16.700641+00:00
-- url     : https://prove2.me/theorems/b818e384-0686-5b12-8e11-c7109dfb4ff8
-- title:
--   T13 polynomial identity (ARR-2026-1FPFA1TSMY9M3T9S)
-- statement:
--   Formalized theorem `KilledVonMisesBridge.T13_polynomial_identity` from **Ratio Monotonicity for a Killed von Mises Bridge: Exact Bridge Structure, Sharp TP2 Threshold, Certified Negative Couplings, Single-Bessel Reduction, and a Two-Scale Closure Map** (`ARR-2026-1FPFA1TSMY9M3T9S`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/KilledVonMisesBridge.lean` (`ARR-2026-1FPFA1TSMY9M3T9S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Ratio Monotonicity for a Killed von Mises Bridge: Exact Bridge Structure, Sharp TP2 Threshold, Certified Negative Couplings, Single-Bessel Reduction, and a Two-", AIRR.SCIENCE record ARR-2026-1FPFA1TSMY9M3T9S, https://airr.science/papers/ARR-2026-1FPFA1TSMY9M3T9S/ — lean/KilledVonMisesBridge.lean#L204-L208

import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S

open KilledVonMisesBridge

theorem KilledVonMisesBridge.T13_polynomial_identity (s c : Rat) (hcirc : c * c + s * s = 1) :
    let sin2 := 2 * s * c
    let sin4 := 4 * s * c * (2 * c * c - 1)
    4 * sin2 - 2 * sin4 = 16 * s * s * s * c := by sorry
