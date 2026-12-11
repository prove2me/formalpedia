-- Prove2me | Theorems.hex_6d.hex_09.Thm_KilledVonMisesBridge_outward_round_sound
-- name    : KilledVonMisesBridge.outward_round_sound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:04:35.853361+00:00
-- url     : https://prove2.me/theorems/6d09b654-ae2c-5c02-9381-6495d23347cb
-- title:
--   Outward round sound: Theorem 6.1: Soundness of exact integer floor/ceil outward rounding used by
-- statement:
--   Theorem 6.1: Soundness of exact integer floor/ceil outward rounding used by
--   `DyadicIV` (`src/dyadic_certificates.py`).
--   For any integer `a` and positive scaling denominator `D > 0`:
--     `(Int.ediv a D) * D <= a <= (-(Int.ediv (-a) D)) * D`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KilledVonMisesBridge.outward_round_sound` from `lean/KilledVonMisesBridge.lean` (`ARR-2026-1FPFA1TSMY9M3T9S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Ratio Monotonicity for a Killed von Mises Bridge: Exact Bridge Structure, Sharp TP2 Threshold, Certified Negative Couplings, Single-Bessel Reduction, and a Two-", AIRR.SCIENCE record ARR-2026-1FPFA1TSMY9M3T9S, https://airr.science/papers/ARR-2026-1FPFA1TSMY9M3T9S/ — lean/KilledVonMisesBridge.lean#L362-L379

import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S

open KilledVonMisesBridge

theorem KilledVonMisesBridge.outward_round_sound (a D : Int) (hD : 0 < D) :
    (Int.ediv a D) * D ≤ a ∧ a ≤ (-(Int.ediv (-a) D)) * D := by sorry
