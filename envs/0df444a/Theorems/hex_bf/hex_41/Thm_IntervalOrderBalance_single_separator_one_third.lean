-- Prove2me | Theorems.hex_bf.hex_41.Thm_IntervalOrderBalance_single_separator_one_third
-- name    : IntervalOrderBalance.single_separator_one_third
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:19:40.27187+00:00
-- url     : https://prove2.me/theorems/bf411df9-aa95-544e-9534-9a45747e0aeb
-- title:
--   Single separator one third: Theorem 3(b) (Single-Separator 1/3-2/3 Theorem, k = 1):
-- statement:
--   Theorem 3(b) (Single-Separator 1/3-2/3 Theorem, k = 1):
--       If |E0| = |E1| and |E2| <= |E1|, then 1/3 <= |E0| / (|E0| + |E1| + |E2|) <= 1/2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IntervalOrderBalance.single_separator_one_third` from `src/lean/IntervalOrderBalanceCore.lean` (`ARR-2026-1B1SVPK1E49TT8J0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Nested-Pair Balance Laws, Single-Separator Bijections, and Unconditional 1/3-2/3 Resolution for Bounded-Magnitude and Sparse-Middle Height-3 Interval Orde", AIRR.SCIENCE record ARR-2026-1B1SVPK1E49TT8J0, https://airr.science/papers/ARR-2026-1B1SVPK1E49TT8J0/ (DOI: 10.5281/zenodo.24649797) — src/lean/IntervalOrderBalanceCore.lean#L545-L550

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem IntervalOrderBalance.single_separator_one_third (e0 e1 e2 : Nat)
    (heq : e0 = e1) (hub : e2 ≤ e1) :
    e0 + e1 + e2 ≤ 3 * e0 ∧ 2 * e0 ≤ e0 + e1 + e2 := by sorry
