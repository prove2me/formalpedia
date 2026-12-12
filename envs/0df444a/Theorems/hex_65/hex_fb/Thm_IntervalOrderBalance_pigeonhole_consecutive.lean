-- Prove2me | Theorems.hex_65.hex_fb.Thm_IntervalOrderBalance_pigeonhole_consecutive
-- name    : IntervalOrderBalance.pigeonhole_consecutive
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:18:35.307916+00:00
-- url     : https://prove2.me/theorems/65fb2226-3660-5026-a825-94ee2f010dd8
-- title:
--   Pigeonhole consecutive: Theorem 4(a) (Pigeonhole Consecutive-Endpoint Lemma):
-- statement:
--   Theorem 4(a) (Pigeonhole Consecutive-Endpoint Lemma):
--       Deleting at most s elements from {0, ..., L-1} with L >= 2*s + 2 always leaves
--       two consecutive surviving indices r and r + 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IntervalOrderBalance.pigeonhole_consecutive` from `src/lean/IntervalOrderBalanceCore.lean` (`ARR-2026-1B1SVPK1E49TT8J0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Nested-Pair Balance Laws, Single-Separator Bijections, and Unconditional 1/3-2/3 Resolution for Bounded-Magnitude and Sparse-Middle Height-3 Interval Orde", AIRR.SCIENCE record ARR-2026-1B1SVPK1E49TT8J0, https://airr.science/papers/ARR-2026-1B1SVPK1E49TT8J0/ (DOI: 10.5281/zenodo.24649797) — src/lean/IntervalOrderBalanceCore.lean#L559-L606

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem IntervalOrderBalance.pigeonhole_consecutive (P : Nat → Bool) :
    ∀ s L : Nat, 2 * s + 2 ≤ L → countFalse P L ≤ s →
    ∃ r : Nat, r + 1 < L ∧ P r = true ∧ P (r + 1) = true := by sorry
