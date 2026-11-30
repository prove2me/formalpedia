-- Prove2me | Theorems.hex_4f.hex_ca.Thm_Kyprianou_Ch06_WorkerC_exponentialMarkedRenewalCount
-- name    : Kyprianou.Ch06.WorkerC.exponentialMarkedRenewalCount
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:43:16.728291+00:00
-- url     : https://prove2.me/theorems/4fca9bf0-8cb0-5fe0-b42d-6692c1501ae6
-- title:
--   Arbitrary-rate exponential mark renewal count with exact path thresholds and increment laws
-- statement:
--   The renewal count from independent exponential marks of common positive rate is a measurable whole-sequence functional, with exact arrival thresholds, monotonicity, origin zero and stationary independent count increments.
-- source:
--   Kyprianou (2006), Theorem 6.10 marked-clock case

import Theorems.hex_2d.hex_69.Thm_Kyprianou_Ch06_WorkerC_exponentialMarksUnitScaling
import Theorems.hex_6c.hex_0d.Thm_Kyprianou_Ch06_WorkerC_renewalCountUniversalLaw
import Theorems.hex_79.hex_f4.Thm_Kyprianou_Ch06_WorkerC_renewalCountUniversalThreshold
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- A rate-scaled renewal count has exact thresholds, stationary independent
increments and is a measurable functional of the whole mark sequence. -/

theorem Kyprianou.Ch06.WorkerC.exponentialMarkedRenewalCount {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (M : Nat → Omega → NNReal) (hM : ∀ i, Measurable (M i))
    (hI : iIndepFun M P) (a : NNReal) (ha : 0 < a)
    (hExp : ∀ (i : Nat) (t : NNReal), P {w | t < M i w} =
      ENNReal.ofReal (Real.exp (-(a : Real) * (t : Real)))) :
    ∃ G : (Nat → NNReal) → NNReal → Nat,
      Measurable G ∧
      (∀ᵐ w ∂P, (G (fun i => M i w) 0 = 0) ∧
        Monotone (G (fun i => M i w)) ∧
        (∀ t : NNReal, ∀ n : Nat, n < G (fun i => M i w) t ↔
          (∑ i ∈ Finset.range (n+1), M i w) ≤ t) ∧
        (∀ t : NNReal, (∑ i ∈ Finset.range (G (fun i => M i w) t), M i w) ≤ t ∧
          t < ∑ i ∈ Finset.range (G (fun i => M i w) t+1), M i w)) ∧
      (∀ s t : NNReal, IdentDistrib
        (fun w => G (fun i => M i w) (s+t)-G (fun i => M i w) s)
        (fun w => G (fun i => M i w) t-G (fun i => M i w) 0) P P) ∧
      (∀ (k : Nat) (times : Fin (k+1) → NNReal), Monotone times →
        iIndepFun (fun (i : Fin k) w =>
          G (fun j => M j w) (times i.succ)-G (fun j => M j w) (times i.castSucc)) P) := by
  sorry
