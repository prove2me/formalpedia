-- Prove2me | Theorems.hex_83.hex_b7.Thm_KilledVonMisesBridge_wronskian_antisym_identity
-- name    : KilledVonMisesBridge.wronskian_antisym_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:04:59.672133+00:00
-- url     : https://prove2.me/theorems/83b7b00a-de1f-5dcb-bd5b-338e22eec634
-- title:
--   Wronskian antisym identity: Theorem 2.1: Exact finite Wronskian antisymmetrization identity
-- statement:
--   Theorem 2.1: Exact finite Wronskian antisymmetrization identity.
--   For any antisymmetric kernel `G(n, m) = -G(m, n)`,
--   `2 * sum_{m, n < N} a_m b_n G(m, n) = sum_{m, n < N} (a_m b_n - a_n b_m) G(m, n)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KilledVonMisesBridge.wronskian_antisym_identity` from `lean/KilledVonMisesBridge.lean` (`ARR-2026-1FPFA1TSMY9M3T9S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Ratio Monotonicity for a Killed von Mises Bridge: Exact Bridge Structure, Sharp TP2 Threshold, Certified Negative Couplings, Single-Bessel Reduction, and a Two-", AIRR.SCIENCE record ARR-2026-1FPFA1TSMY9M3T9S, https://airr.science/papers/ARR-2026-1FPFA1TSMY9M3T9S/ — lean/KilledVonMisesBridge.lean#L153-L196

import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S

open KilledVonMisesBridge

theorem KilledVonMisesBridge.wronskian_antisym_identity (N : Nat) (a b : Nat → Rat) (G : Nat → Nat → Rat)
    (hanti : ∀ m n, G n m = -G m n) :
    2 * finSum N (fun m => finSum N (fun n => a m * b n * G m n)) =
    finSum N (fun m => finSum N (fun n => (a m * b n - a n * b m) * G m n)) := by sorry
