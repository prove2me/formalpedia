-- Prove2me | Theorems.hex_73.hex_c3.Thm_IntervalOrderBalance_gap_inclusion_exclusion
-- name    : IntervalOrderBalance.gap_inclusion_exclusion
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:17:13.452257+00:00
-- url     : https://prove2.me/theorems/73c39078-446b-52f0-83d6-ec32f1b661a7
-- title:
--   Gap inclusion exclusion: Universal inclusion-exclusion gap bound: N_2 <= N_1 + N_3
-- statement:
--   Universal inclusion-exclusion gap bound: N_2 <= N_1 + N_3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IntervalOrderBalance.gap_inclusion_exclusion` from `src/lean/IntervalOrderBalanceCore.lean` (`ARR-2026-1B1SVPK1E49TT8J0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Nested-Pair Balance Laws, Single-Separator Bijections, and Unconditional 1/3-2/3 Resolution for Bounded-Magnitude and Sparse-Middle Height-3 Interval Orde", AIRR.SCIENCE record ARR-2026-1B1SVPK1E49TT8J0, https://airr.science/papers/ARR-2026-1B1SVPK1E49TT8J0/ (DOI: 10.5281/zenodo.24649797) — src/lean/IntervalOrderBalanceCore.lean#L64-L71

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem IntervalOrderBalance.gap_inclusion_exclusion (N1 N2 N3 cardA cardB cardU cardI : Nat)
    (hcov : N2 ≤ cardA + cardB)
    (hie : cardA + cardB = cardU + cardI)
    (hU : cardU ≤ N1)
    (hI : cardI ≤ N3) :
    N2 ≤ N1 + N3 := by sorry
