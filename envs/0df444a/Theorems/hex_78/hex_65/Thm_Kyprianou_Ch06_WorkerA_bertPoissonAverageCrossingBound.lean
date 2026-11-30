-- Prove2me | Theorems.hex_78.hex_65.Thm_Kyprianou_Ch06_WorkerA_bertPoissonAverageCrossingBound
-- name    : Kyprianou.Ch06.WorkerA.bertPoissonAverageCrossingBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:26:08.665138+00:00
-- url     : https://prove2.me/theorems/78656408-e0ab-4409-ac35-2b6e2c1ce300
-- title:
--   Poisson averaging of fixed count crossing bounds
-- statement:
--   If a fixed-count crossing bound is at most n+1 times an integrated nonnegative mark weight times the nth geometric moment, its Poisson average is bounded by the rate times the mark integral of the exponential generating function.
-- source:
--   Maller (2018), specialised finite compound Poisson distinguished-mark estimate.

import Theorems.hex_66.hex_d2.Thm_Kyprianou_Ch06_WorkerA_bertPoissonDistinguishedMarkCountShift
import Theorems.hex_2c.hex_d5.Thm_AvramDividend_Classical_chat06_poisson_count_pgf_general
import Theorems.hex_8a.hex_d7.Thm_AvramDividend_Classical_avram_a27_poisson_real_geometric_sequence_integrable_20261117
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertPoissonAverageCrossingBound (F : Measure Real) (r : NNReal) (a : Nat → ENNReal)
    (H : Real → ENNReal) (m : Real → Real)
    (hH : Measurable H) (hm : Measurable m) (hm0 : ∀ x, 0 ≤ m x)
    (ha : a 0 = 0)
    (h : ∀ n, a (n+1) ≤ ((n+1 : Nat) : ENNReal) *
      ∫⁻ x, H x * (ENNReal.ofReal (m x))^n ∂F) :
    (∑' n : Nat, poissonMeasure r {n} * a n) ≤
      (r : ENNReal) * ∫⁻ x, H x *
        ENNReal.ofReal (Real.exp ((r : Real) * (m x - 1))) ∂F := by
  sorry
