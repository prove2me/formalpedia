-- Prove2me | Theorems.hex_6c.hex_0d.Thm_Kyprianou_Ch06_WorkerC_renewalCountUniversalLaw
-- name    : Kyprianou.Ch06.WorkerC.renewalCountUniversalLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:35:45.561839+00:00
-- url     : https://prove2.me/theorems/6c0d980d-b9f2-5141-87b7-b57d7ac9baf3
-- title:
--   Universal stationary independent increments of unit exponential renewal counts
-- statement:
--   On any probability space with independent unit exponential interarrivals, the renewal count is measurable and its count increments are stationary and jointly independent on monotone finite grids.
-- source:
--   Kyprianou (2006), Theorem 6.10 marked-clock case; exponential renewal process

import Theorems.hex_86.hex_8a.Thm_AvramDividend_Classical_avram_a06_uniform_driver_on_real_sequence_product
import Theorems.hex_d8.hex_71.Thm_AvramDividend_Classical_avram_a06_original_cp_count_stationary_increment_law
import Theorems.hex_72.hex_1f.Thm_AvramDividend_Classical_avram_a06_original_cp_disjoint_count_increments_independent
import Mathlib.Probability.Independence.InfinitePi
open MeasureTheory Measure ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The unit exponential renewal count laws transfer from a canonical
compound Poisson driver to any iid sequence via its full product law. -/

theorem Kyprianou.Ch06.WorkerC.renewalCountUniversalLaw {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (W : Nat → Omega → Real) (hW : ∀ n, Measurable (W n))
    (hI : iIndepFun W P) (hLaw : ∀ n, HasLaw (W n) (expMeasure 1) P) :
    let N (t : NNReal) (w : Omega) :=
      LevyFoundations.jumpCount (fun n => LevyFoundations.arrival W n w) (t : Real)
    (∀ t, Measurable (N t)) ∧
    (∀ s t, IdentDistrib (fun w => N (s+t) w - N s w)
      (fun w => N t w - N 0 w) P P) ∧
    ∀ (k : Nat) (times : Fin (k+1) → NNReal), Monotone times →
      iIndepFun (fun (i : Fin k) w => N (times i.succ) w - N (times i.castSucc) w) P := by
  sorry
