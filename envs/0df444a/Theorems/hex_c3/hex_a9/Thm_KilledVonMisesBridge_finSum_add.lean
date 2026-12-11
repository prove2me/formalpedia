-- Prove2me | Theorems.hex_c3.hex_a9.Thm_KilledVonMisesBridge_finSum_add
-- name    : KilledVonMisesBridge.finSum_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:02:41.967109+00:00
-- url     : https://prove2.me/theorems/c3a95608-2a12-55b9-9100-a6e2af5e4e09
-- title:
--   Fin Sum add (ARR-2026-1FPFA1TSMY9M3T9S)
-- statement:
--   Formalized theorem `KilledVonMisesBridge.finSum_add` from **Ratio Monotonicity for a Killed von Mises Bridge: Exact Bridge Structure, Sharp TP2 Threshold, Certified Negative Couplings, Single-Bessel Reduction, and a Two-Scale Closure Map** (`ARR-2026-1FPFA1TSMY9M3T9S`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/KilledVonMisesBridge.lean` (`ARR-2026-1FPFA1TSMY9M3T9S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Ratio Monotonicity for a Killed von Mises Bridge: Exact Bridge Structure, Sharp TP2 Threshold, Certified Negative Couplings, Single-Bessel Reduction, and a Two-", AIRR.SCIENCE record ARR-2026-1FPFA1TSMY9M3T9S, https://airr.science/papers/ARR-2026-1FPFA1TSMY9M3T9S/ — lean/KilledVonMisesBridge.lean#L119-L126

import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S

open KilledVonMisesBridge

theorem KilledVonMisesBridge.finSum_add (N : Nat) (f g : Nat → Rat) :
    finSum N (fun i => f i + g i) = finSum N f + finSum N g := by sorry
