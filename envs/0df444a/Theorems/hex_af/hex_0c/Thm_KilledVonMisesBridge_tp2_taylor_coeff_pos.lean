-- Prove2me | Theorems.hex_af.hex_0c.Thm_KilledVonMisesBridge_tp2_taylor_coeff_pos
-- name    : KilledVonMisesBridge.tp2_taylor_coeff_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:04:11.957305+00:00
-- url     : https://prove2.me/theorems/af0cea17-448a-5b84-8d66-f14371b5bcbb
-- title:
--   Tp2 taylor coeff pos: Theorem 4.2: Strict positivity of every Taylor coefficient `n >= 3` in
-- statement:
--   Theorem 4.2: Strict positivity of every Taylor coefficient `n >= 3` in
--   `(w / 3) (cosh w - 1) - sinh w + w = sum_{n >= 3} ((2n - 4) / (3 (2n - 1)!)) w^(2n - 1)`,
--   proving `psi(z) < 2/3` for all `z > 0` and the sharp TP2 threshold `beta <= 3/2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KilledVonMisesBridge.tp2_taylor_coeff_pos` from `lean/KilledVonMisesBridge.lean` (`ARR-2026-1FPFA1TSMY9M3T9S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Ratio Monotonicity for a Killed von Mises Bridge: Exact Bridge Structure, Sharp TP2 Threshold, Certified Negative Couplings, Single-Bessel Reduction, and a Two-", AIRR.SCIENCE record ARR-2026-1FPFA1TSMY9M3T9S, https://airr.science/papers/ARR-2026-1FPFA1TSMY9M3T9S/ — lean/KilledVonMisesBridge.lean#L305-L312

import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S

open KilledVonMisesBridge

theorem KilledVonMisesBridge.tp2_taylor_coeff_pos (n : Nat) (hn : 3 ≤ n) :
    (0 : Int) < 2 * (n : Int) - 4 := by sorry
