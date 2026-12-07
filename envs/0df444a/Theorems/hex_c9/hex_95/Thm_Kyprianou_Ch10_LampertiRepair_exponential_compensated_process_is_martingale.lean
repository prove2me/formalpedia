-- Prove2me | Theorems.hex_c9.hex_95.Thm_Kyprianou_Ch10_LampertiRepair_exponential_compensated_process_is_martingale
-- name    : Kyprianou.Ch10.LampertiRepair.exponential_compensated_process_is_martingale
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:51:34.210686+00:00
-- url     : https://prove2.me/theorems/c99566ac-aaac-5936-b52d-4520d59cd81c
-- title:
--   The exponential compensated process is an actual martingale
-- statement:
--   Use the exact original finite-time integral identity and its validated adaptedness and integrability.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.exponential_compensated_process_is_martingale {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (F : Filtration ℝ≥0 m) (L : ℝ≥0 → Ω → ℝ) (ψ : ℝ)
    (hNon : ∀ t w, 0 ≤ L t w)
    (hInt : ∀ t, Integrable (L t) P)
    (hAdapt : ∀ t, Measurable[F t] (L t))
    (hR : ∀ w t, ContinuousWithinAt (fun s => L s w) (Ici t) t)
    (hJ : Measurable (fun p : ℝ × Ω => L (Real.toNNReal p.1) p.2))
    (hStep : ∀ s t : ℝ≥0, s ≤ t → ∀ A : Set Ω, MeasurableSet[F s] A →
      (∫ w in A, L t w ∂P) = Real.exp (((t : ℝ)-(s : ℝ))*ψ) * ∫ w in A, L s w ∂P) :
    Martingale (fun (t : ℝ≥0) w => L t w -
      ψ * (∫ r in Ioc (0 : ℝ) (t : ℝ), L (Real.toNNReal r) w)) F P := by
  sorry
