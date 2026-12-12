-- Prove2me | Theorems.hex_7f.hex_4b.Thm_IntervalOrderBalance_linear_sum_preserves_balance
-- name    : IntervalOrderBalance.linear_sum_preserves_balance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:18:59.054424+00:00
-- url     : https://prove2.me/theorems/7f4bdf1e-2c8a-5b21-8d2b-c190ac5d491c
-- title:
--   Linear sum preserves balance: Linear-sum balance preservation: multiplying numerator and denominator by M preserves [1/3, 2/3]
-- statement:
--   Linear-sum balance preservation: multiplying numerator and denominator by M preserves [1/3, 2/3].
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IntervalOrderBalance.linear_sum_preserves_balance` from `src/lean/IntervalOrderBalanceCore.lean` (`ARR-2026-1B1SVPK1E49TT8J0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Nested-Pair Balance Laws, Single-Separator Bijections, and Unconditional 1/3-2/3 Resolution for Bounded-Magnitude and Sparse-Middle Height-3 Interval Orde", AIRR.SCIENCE record ARR-2026-1B1SVPK1E49TT8J0, https://airr.science/papers/ARR-2026-1B1SVPK1E49TT8J0/ (DOI: 10.5281/zenodo.24649797) — src/lean/IntervalOrderBalanceCore.lean#L635-L645

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem IntervalOrderBalance.linear_sum_preserves_balance (c e M : Nat) (hbal : e ≤ 3 * c) (hbal2 : 3 * c ≤ 2 * e) :
    e * M ≤ 3 * (c * M) ∧ 3 * (c * M) ≤ 2 * (e * M) := by sorry
