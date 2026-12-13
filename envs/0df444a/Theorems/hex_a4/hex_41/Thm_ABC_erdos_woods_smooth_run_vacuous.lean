-- Prove2me | Theorems.hex_a4.hex_41.Thm_ABC_erdos_woods_smooth_run_vacuous
-- name    : ABC.erdos_woods_smooth_run_vacuous
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-13T09:19:37.607992+00:00
-- url     : https://prove2.me/theorems/a44163bc-ab0a-51d3-8bcf-bd6bffd0111e
-- title:
--   Erdos-Woods: smooth runs of any length exist (smoothness route is vacuous)
-- statement:
--   The smooth-numbers necessary condition for the Erdos-Woods conjecture is vacuous: for every run length N there are a gap d >= 1 and a starting point x >= 1 such that every prime divisor of x+i divides d for all i < N. Explicitly d = (N+1)! and x = 1. Since a genuine Erdos-Woods counterexample forces every prime of a+i to divide the gap (see ABC.erdos_woods_radical_dvd_gap), this shows that no bound on N can be obtained from smoothness alone; the content of the conjecture is the radical equality, an S-unit condition.
-- source:
--   Erdos-Woods (1981); P. Langevin (1993); S. S. Laishram and T. N. Shorey, arXiv:1612.05438, Thm 9.1.

import Mathlib

set_option autoImplicit false

namespace ABC

/-- **The smooth-run necessary condition of Erdős–Woods is vacuous.**

In any counterexample of the radical form of the Erdős–Woods conjecture with run length `N`
and gap `d`, every prime divisor of `a + i` (`i < N`) divides `d` (see
`ABC.erdos_woods_radical_dvd_gap`), i.e. the run `a, a+1, …, a+N-1` consists of `d`-smooth
integers.  This node records that this necessary condition carries **no** information about
`N`: for every `N` there is a single `d` and a run of `N` consecutive integers all of whose
prime divisors divide `d`.  Explicitly `d = (N+1)!` and `x = 1` work, because `1 + i ≤ N + 1`
divides `(N+1)!` for `i < N`.  Hence no bound on the run length can be extracted from
smoothness alone; the actual content of Erdős–Woods is the *radical equality*, i.e. an
`S`-unit condition, not smoothness. -/
theorem erdos_woods_smooth_run_vacuous (N : ℕ) :
    ∃ d x : ℕ, 1 ≤ d ∧ 1 ≤ x ∧
      ∀ i : ℕ, i < N → ∀ p : ℕ, Nat.Prime p → p ∣ x + i → p ∣ d := by
  sorry

end ABC
