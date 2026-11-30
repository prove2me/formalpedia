-- Prove2me | Theorems.hex_61.hex_e6.Thm_WeakGoldbach_symmetric_vonMangoldt_off_diagonal_lower_bound_above_2e18
-- name    : WeakGoldbach.symmetric_vonMangoldt_off_diagonal_lower_bound_above_2e18
-- status  : Open
-- author  : @Eyal1990
-- created : 2026-09-25T14:27:32.127513+00:00
-- url     : https://prove2.me/theorems/61e6c708-3741-44bf-a54d-9bf1ea596641
-- title:
--   Off-diagonal symmetric von Mangoldt lower bound
-- statement:
--   For every natural number m greater than 2 times 10^18, the sum of the symmetric von Mangoldt products over offsets 1 <= t < m-1 is at least (5/4) times m times the singular-series factor over odd prime divisors of 2m. This isolates the analytic contribution away from the central diagonal t=0.
-- source:
--   Auxiliary off-diagonal strengthening of the finite-threshold symmetric von Mangoldt lower-bound problem. The Hardy-Littlewood heuristic motivates the singular-series main term; the cited conjectural literature does not assert or prove this finite-threshold inequality.

import Mathlib

namespace WeakGoldbach

theorem symmetric_vonMangoldt_off_diagonal_lower_bound_above_2e18
    (m : Nat) (hm : 2 * 10 ^ 18 < m) :
    (5 / 4 : Real) *
        Finset.prod ((2 * m).primeFactors.filter (fun p => 2 < p))
          (fun p => ((p : Real) - 1) / ((p : Real) - 2)) *
        (m : Real)
      <= Finset.sum ((Finset.range (m - 1)).erase 0)
          (fun t => (ArithmeticFunction.vonMangoldt (m - t) : Real) *
            (ArithmeticFunction.vonMangoldt (m + t) : Real)) := by
  sorry

end WeakGoldbach
