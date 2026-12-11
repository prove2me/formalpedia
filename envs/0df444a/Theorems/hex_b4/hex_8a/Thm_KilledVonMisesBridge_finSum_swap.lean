-- Prove2me | Theorems.hex_b4.hex_8a.Thm_KilledVonMisesBridge_finSum_swap
-- name    : KilledVonMisesBridge.finSum_swap
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:04:53.71751+00:00
-- url     : https://prove2.me/theorems/b48a2767-7bd3-518c-8305-2a2af4201593
-- title:
--   Fin Sum swap (ARR-2026-1FPFA1TSMY9M3T9S)
-- statement:
--   Formalized theorem `KilledVonMisesBridge.finSum_swap` from **Ratio Monotonicity for a Killed von Mises Bridge: Exact Bridge Structure, Sharp TP2 Threshold, Certified Negative Couplings, Single-Bessel Reduction, and a Two-Scale Closure Map** (`ARR-2026-1FPFA1TSMY9M3T9S`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/KilledVonMisesBridge.lean` (`ARR-2026-1FPFA1TSMY9M3T9S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Ratio Monotonicity for a Killed von Mises Bridge: Exact Bridge Structure, Sharp TP2 Threshold, Certified Negative Couplings, Single-Bessel Reduction, and a Two-", AIRR.SCIENCE record ARR-2026-1FPFA1TSMY9M3T9S, https://airr.science/papers/ARR-2026-1FPFA1TSMY9M3T9S/ — lean/KilledVonMisesBridge.lean#L142-L151

import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S

open KilledVonMisesBridge

theorem KilledVonMisesBridge.finSum_swap (M N : Nat) (f : Nat → Nat → Rat) :
    finSum M (fun i => finSum N (fun j => f i j)) =
    finSum N (fun j => finSum M (fun i => f i j)) := by sorry
