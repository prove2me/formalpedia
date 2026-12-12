-- Prove2me | Theorems.hex_da.hex_96.Thm_IntervalOrderBalance_twin_balance_half
-- name    : IntervalOrderBalance.twin_balance_half
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:18:52.808658+00:00
-- url     : https://prove2.me/theorems/da96e9f7-7163-588d-a8c6-c5c5b8143d37
-- title:
--   Twin balance half: Twin-symmetry balance law: swapping identical intervals yields exact balance 1/2 >= 1/3
-- statement:
--   Twin-symmetry balance law: swapping identical intervals yields exact balance 1/2 >= 1/3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IntervalOrderBalance.twin_balance_half` from `src/lean/IntervalOrderBalanceCore.lean` (`ARR-2026-1B1SVPK1E49TT8J0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Nested-Pair Balance Laws, Single-Separator Bijections, and Unconditional 1/3-2/3 Resolution for Bounded-Magnitude and Sparse-Middle Height-3 Interval Orde", AIRR.SCIENCE record ARR-2026-1B1SVPK1E49TT8J0, https://airr.science/papers/ARR-2026-1B1SVPK1E49TT8J0/ (DOI: 10.5281/zenodo.24649797) — src/lean/IntervalOrderBalanceCore.lean#L626-L633

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem IntervalOrderBalance.twin_balance_half (e_xy e_yx : Nat) (hsym : e_xy = e_yx) :
    3 * e_xy ≥ e_xy + e_yx ∧ 2 * e_xy = e_xy + e_yx := by sorry
