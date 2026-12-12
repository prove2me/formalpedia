-- Prove2me | Theorems.hex_50.hex_f7.Thm_IntervalOrderBalance_outer_dom_of_lc
-- name    : IntervalOrderBalance.outer_dom_of_lc
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:17:21.816471+00:00
-- url     : https://prove2.me/theorems/50f7eddf-e948-5d6e-b882-322d9a6fb987
-- title:
--   Outer dom of lc: Log-concavity with positive finite support [0, N) implies outer dominance on [0, N):
-- statement:
--   Log-concavity with positive finite support [0, N) implies outer dominance on [0, N):
--       for every j + d < N, f(0) * f(j + d) <= f(j) * f(d).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IntervalOrderBalance.outer_dom_of_lc` from `src/lean/IntervalOrderBalanceCore.lean` (`ARR-2026-1B1SVPK1E49TT8J0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Nested-Pair Balance Laws, Single-Separator Bijections, and Unconditional 1/3-2/3 Resolution for Bounded-Magnitude and Sparse-Middle Height-3 Interval Orde", AIRR.SCIENCE record ARR-2026-1B1SVPK1E49TT8J0, https://airr.science/papers/ARR-2026-1B1SVPK1E49TT8J0/ (DOI: 10.5281/zenodo.24649797) — src/lean/IntervalOrderBalanceCore.lean#L100-L166

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem IntervalOrderBalance.outer_dom_of_lc (a : Nat → Nat) (N : Nat)
    (hpos : ∀ k, k < N → 0 < a k)
    (hlc : ∀ k, k + 2 < N → a k * a (k + 2) ≤ a (k + 1) * a (k + 1)) :
    ∀ d j : Nat, j + d < N → a 0 * a (j + d) ≤ a j * a d := by sorry
