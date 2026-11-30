-- Prove2me | Theorems.hex_79.hex_f4.Thm_Kyprianou_Ch06_WorkerC_renewalCountUniversalThreshold
-- name    : Kyprianou.Ch06.WorkerC.renewalCountUniversalThreshold
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:38:02.164135+00:00
-- url     : https://prove2.me/theorems/79f4b6d5-515c-5482-84c9-4720e2903f03
-- title:
--   Universal exact thresholds for iid unit exponential renewal counts
-- statement:
--   For arbitrary iid positive unit exponential interarrivals the renewal count has exact partial-sum thresholds simultaneously at all real times and indices almost surely.
-- source:
--   Kyprianou (2006), Theorem 6.10 marked-clock case

import Theorems.hex_86.hex_8a.Thm_AvramDividend_Classical_avram_a06_uniform_driver_on_real_sequence_product
import Theorems.hex_9a.hex_47.Thm_levy_foundations_compoundDriverArrivalDiverges
import Mathlib.Probability.Independence.InfinitePi
open MeasureTheory Measure ProbabilityTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Arbitrary iid exponential waits have finite renewal counts and exact
arrival thresholds on a common conull event. -/

theorem Kyprianou.Ch06.WorkerC.renewalCountUniversalThreshold {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (W : Nat → Omega → Real) (hW : ∀ n, Measurable (W n))
    (hI : iIndepFun W P) (hLaw : ∀ n, HasLaw (W n) (expMeasure 1) P)
    (hpos : ∀ᵐ w ∂P, ∀ n, 0 < W n w) :
    ∀ᵐ w ∂P, ∀ u : Real, ∀ k : Nat,
      k < LevyFoundations.jumpCount (fun n => LevyFoundations.arrival W n w) u ↔
        (∑ i ∈ Finset.range (k+1), W i w) ≤ u := by
  sorry
