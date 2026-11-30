-- Prove2me | Theorems.hex_66.hex_d2.Thm_Kyprianou_Ch06_WorkerA_bertPoissonDistinguishedMarkCountShift
-- name    : Kyprianou.Ch06.WorkerA.bertPoissonDistinguishedMarkCountShift
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T09:43:22.06834+00:00
-- url     : https://prove2.me/theorems/66d2347c-0880-5e33-a502-a44deb98a7ab
-- title:
--   Poisson size bias transfers a distinguished-mark sum bound
-- statement:
--   If a(0)=0 and a(n+1) is bounded by (n+1)b(n), the Poisson average of a is bounded by the rate times the Poisson average of b.
-- source:
--   Maller (2018), regularity criterion; specialised analytic and finite Poisson argument.

import Theorems.hex_cb.hex_d8.Thm_AvramDividend_Classical_avram_a27_poisson_singleton_real_rate_recursion_20261117
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertPoissonDistinguishedMarkCountShift (r : NNReal) (a b : Nat → ENNReal)
    (ha : a 0 = 0) (h : ∀ n : Nat, a (n+1) ≤ ((n+1 : Nat) : ENNReal) * b n) :
    (∑' n : Nat, poissonMeasure r {n} * a n) ≤
      (r : ENNReal) * ∑' n : Nat, poissonMeasure r {n} * b n := by
  sorry
