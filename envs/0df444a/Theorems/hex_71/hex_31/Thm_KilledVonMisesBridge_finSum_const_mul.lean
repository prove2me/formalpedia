-- Prove2me | Theorems.hex_71.hex_31.Thm_KilledVonMisesBridge_finSum_const_mul
-- name    : KilledVonMisesBridge.finSum_const_mul
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:02:50.758826+00:00
-- url     : https://prove2.me/theorems/7131e03e-ef42-5a57-94f5-dffd852471d5
-- title:
--   Fin Sum const mul (ARR-2026-1FPFA1TSMY9M3T9S)
-- statement:
--   Formalized theorem `KilledVonMisesBridge.finSum_const_mul` from **Ratio Monotonicity for a Killed von Mises Bridge: Exact Bridge Structure, Sharp TP2 Threshold, Certified Negative Couplings, Single-Bessel Reduction, and a Two-Scale Closure Map** (`ARR-2026-1FPFA1TSMY9M3T9S`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/KilledVonMisesBridge.lean` (`ARR-2026-1FPFA1TSMY9M3T9S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Ratio Monotonicity for a Killed von Mises Bridge: Exact Bridge Structure, Sharp TP2 Threshold, Certified Negative Couplings, Single-Bessel Reduction, and a Two-", AIRR.SCIENCE record ARR-2026-1FPFA1TSMY9M3T9S, https://airr.science/papers/ARR-2026-1FPFA1TSMY9M3T9S/ — lean/KilledVonMisesBridge.lean#L128-L135

import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S

open KilledVonMisesBridge

theorem KilledVonMisesBridge.finSum_const_mul (N : Nat) (c : Rat) (f : Nat → Rat) :
    finSum N (fun i => c * f i) = c * finSum N f := by sorry
