-- Prove2me | Theorems.hex_4a.hex_3c.Thm_Kyprianou_Ch06_WorkerC_scaledRenewalCountPastFactor
-- name    : Kyprianou.Ch06.WorkerC.scaledRenewalCountPastFactor
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:45:36.575964+00:00
-- url     : https://prove2.me/theorems/4a3ca5dd-bb76-5df6-8787-369867ef1060
-- title:
--   Exponential renewal count increment factors from the entire observed past at any positive rate
-- statement:
--   For iid exponential marks and a measurable renewal count satisfying exact thresholds almost surely, every atom of the future count increment factors from arbitrary events of the observed count history.
-- source:
--   Kyprianou (2006), Theorem 6.10 marked-clock case

import Theorems.hex_2d.hex_69.Thm_Kyprianou_Ch06_WorkerC_exponentialMarksUnitScaling
import Theorems.hex_db.hex_7c.Thm_AvramDividend_Classical_avram_a06_positive_future_count_factor_from_ae_history
import Theorems.hex_51.hex_83.Thm_AvramDividend_Classical_avram_a06_zero_future_factor_from_ae_history
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Future renewal-count increments factor from every event in the whole
past count history, for arbitrary positive exponential rate. -/

theorem Kyprianou.Ch06.WorkerC.scaledRenewalCountPastFactor {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (M : Nat → Omega → NNReal) (hM : ∀ i, Measurable (M i))
    (hI : iIndepFun M P) (a : NNReal) (ha : 0 < a)
    (hExp : ∀ (i : Nat) (t : NNReal), P {w | t < M i w} =
      ENNReal.ofReal (Real.exp (-(a : Real) * (t : Real))))
    (N : NNReal → Omega → Nat) (hN : ∀ t, Measurable (N t))
    (hTh : ∀ᵐ w ∂P, ∀ t n, n < N t w ↔
      (∑ i ∈ Finset.range (n+1), M i w) ≤ t)
    (s t : NNReal) (H : Set Omega)
    (hH : @MeasurableSet Omega
      (MeasurableSpace.comap (fun w (u : Iic s) => N u.1 w) inferInstance) H)
    (k : Nat) :
    P (H ∩ {w | N (s+t) w - N s w = k}) =
      P H * P {w | N (s+t) w - N s w = k} := by
  sorry
