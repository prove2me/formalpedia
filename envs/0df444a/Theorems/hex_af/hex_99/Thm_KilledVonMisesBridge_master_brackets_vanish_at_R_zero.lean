-- Prove2me | Theorems.hex_af.hex_99.Thm_KilledVonMisesBridge_master_brackets_vanish_at_R_zero
-- name    : KilledVonMisesBridge.master_brackets_vanish_at_R_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:03:43.147818+00:00
-- url     : https://prove2.me/theorems/af9915ff-fce0-51c3-9c47-c05f4fd84945
-- title:
--   Master brackets vanish at R zero: Theorem 3.2: Vanishing of both master-formula brackets `N` and `D` at the two
-- statement:
--   Theorem 3.2: Vanishing of both master-formula brackets `N` and `D` at the two
--   singular `R = 0` corners `(P, Q) = (1, 0)` and `(P, Q) = (0, 1)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KilledVonMisesBridge.master_brackets_vanish_at_R_zero` from `lean/KilledVonMisesBridge.lean` (`ARR-2026-1FPFA1TSMY9M3T9S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Ratio Monotonicity for a Killed von Mises Bridge: Exact Bridge Structure, Sharp TP2 Threshold, Certified Negative Couplings, Single-Bessel Reduction, and a Two-", AIRR.SCIENCE record ARR-2026-1FPFA1TSMY9M3T9S, https://airr.science/papers/ARR-2026-1FPFA1TSMY9M3T9S/ — lean/KilledVonMisesBridge.lean#L243-L252

import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S

open KilledVonMisesBridge

theorem KilledVonMisesBridge.master_brackets_vanish_at_R_zero (C : Rat) :
    let N := fun cs ss ca => C * (2 * cs * cs - 1) + ca * (C * cs - ss * ss)
    let D := fun cs ca => cs + ca
    (N (-1) 0 1 = 0 ∧ D (-1) 1 = 0) ∧
    (N 1 0 (-1) = 0 ∧ D 1 (-1) = 0) := by sorry
