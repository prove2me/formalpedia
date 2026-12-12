-- Prove2me | Theorems.hex_c2.hex_ab.Thm_IntervalOrderBalance_interval_pair_dichotomy
-- name    : IntervalOrderBalance.interval_pair_dichotomy
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:16:30.344149+00:00
-- url     : https://prove2.me/theorems/c2abdb64-4c9b-542f-8679-d92ebee16e8b
-- title:
--   Interval pair dichotomy: Theorem 1(d) (Fishburn Dichotomy): Every pair of intervals satisfies Type I (Dominance)
-- statement:
--   Theorem 1(d) (Fishburn Dichotomy): Every pair of intervals satisfies Type I (Dominance)
--       or Type II (Nested) in one of the two orientations.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IntervalOrderBalance.interval_pair_dichotomy` from `src/lean/IntervalOrderBalanceCore.lean` (`ARR-2026-1B1SVPK1E49TT8J0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Nested-Pair Balance Laws, Single-Separator Bijections, and Unconditional 1/3-2/3 Resolution for Bounded-Magnitude and Sparse-Middle Height-3 Interval Orde", AIRR.SCIENCE record ARR-2026-1B1SVPK1E49TT8J0, https://airr.science/papers/ARR-2026-1B1SVPK1E49TT8J0/ (DOI: 10.5281/zenodo.24649797) — src/lean/IntervalOrderBalanceCore.lean#L23-L34

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem IntervalOrderBalance.interval_pair_dichotomy (a b : Int × Int) :
    ivDom a b ∨ ivDom b a ∨ ivNest a b ∨ ivNest b a := by sorry
