-- Prove2me | Theorems.hex_c8.hex_aa.Thm_IntervalOrderBalance_nested_balance_two_sevenths
-- name    : IntervalOrderBalance.nested_balance_two_sevenths
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:18:18.395187+00:00
-- url     : https://prove2.me/theorems/c8aaf749-8aa3-595f-a0ab-9ddde3be9b7c
-- title:
--   Nested balance two sevenths: Theorem 2(c)(ii) (Sharp Nested-Pair 2/7 Theorem at delta <= 1, strictly beating BFT 0.2764):
-- statement:
--   Theorem 2(c)(ii) (Sharp Nested-Pair 2/7 Theorem at delta <= 1, strictly beating BFT 0.2764):
--       From a0*Sm <= Pm^2, m=3 tangent (6*Pp <= 2*Sp + 6*a0), zero-loss quadratic bound
--       Pp*(Pp+a0) <= 2*a0*Sp, and average-height gap Sp - Sm <= Pp + Pm, we have:
--         2 * (Pp + Pm) <= 7 * Pm   (i.e. P_- / (P_+ + P_-) >= 2/7).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IntervalOrderBalance.nested_balance_two_sevenths` from `src/lean/IntervalOrderBalanceCore.lean` (`ARR-2026-1B1SVPK1E49TT8J0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Nested-Pair Balance Laws, Single-Separator Bijections, and Unconditional 1/3-2/3 Resolution for Bounded-Magnitude and Sparse-Middle Height-3 Interval Orde", AIRR.SCIENCE record ARR-2026-1B1SVPK1E49TT8J0, https://airr.science/papers/ARR-2026-1B1SVPK1E49TT8J0/ (DOI: 10.5281/zenodo.24649797) — src/lean/IntervalOrderBalanceCore.lean#L457-L529

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem IntervalOrderBalance.nested_balance_two_sevenths (a0 Pm Pp Sm Sp : Int)
    (ha0 : 0 < a0)
    (hPm : a0 ≤ Pm)
    (hSm : a0 * Sm ≤ Pm * Pm)
    (htan3 : 6 * Pp ≤ 2 * Sp + 6 * a0)
    (hSp : Pp * (Pp + a0) ≤ 2 * a0 * Sp)
    (hgap : Sp - Sm ≤ Pp + Pm) :
    2 * (Pp + Pm) ≤ 7 * Pm := by sorry
