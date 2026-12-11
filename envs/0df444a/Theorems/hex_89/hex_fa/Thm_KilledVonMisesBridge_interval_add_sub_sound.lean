-- Prove2me | Theorems.hex_89.hex_fa.Thm_KilledVonMisesBridge_interval_add_sub_sound
-- name    : KilledVonMisesBridge.interval_add_sub_sound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:04:41.651894+00:00
-- url     : https://prove2.me/theorems/89fa0d6f-d1c4-5cfb-80fb-aea70f32c45d
-- title:
--   Interval add sub sound: Theorem 6.2: Interval addition and subtraction enclosure soundness
-- statement:
--   Theorem 6.2: Interval addition and subtraction enclosure soundness.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KilledVonMisesBridge.interval_add_sub_sound` from `lean/KilledVonMisesBridge.lean` (`ARR-2026-1FPFA1TSMY9M3T9S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Ratio Monotonicity for a Killed von Mises Bridge: Exact Bridge Structure, Sharp TP2 Threshold, Certified Negative Couplings, Single-Bessel Reduction, and a Two-", AIRR.SCIENCE record ARR-2026-1FPFA1TSMY9M3T9S, https://airr.science/papers/ARR-2026-1FPFA1TSMY9M3T9S/ — lean/KilledVonMisesBridge.lean#L381-L389

import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S

open KilledVonMisesBridge

theorem KilledVonMisesBridge.interval_add_sub_sound (a_lo a_hi b_lo b_hi x y : Rat)
    (hx1 : a_lo ≤ x) (hx2 : x ≤ a_hi)
    (hy1 : b_lo ≤ y) (hy2 : y ≤ b_hi) :
    (a_lo + b_lo ≤ x + y ∧ x + y ≤ a_hi + b_hi) ∧
    (a_lo - b_hi ≤ x - y ∧ x - y ≤ a_hi - b_lo) := by sorry
