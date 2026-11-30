-- Prove2me | Theorems.hex_bd.hex_e5.Thm_Kyprianou_Ch06_WorkerC1_countableGridResidualMaximalBound
-- name    : Kyprianou.Ch06.WorkerC1.countableGridResidualMaximalBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T05:04:30.144857+00:00
-- url     : https://prove2.me/theorems/bde50d57-27dc-41a7-8ffc-f4a15a86fa48
-- title:
--   Countable-grid maximal inequality for adapted residual integral estimates
-- statement:
--   The finite-grid residual maximal inequality extends to any countable set of nonnegative sample times with an increasing filtration.
-- source:
--   Regenerative contact-mesh convergence, continuity from below.

import Theorems.hex_20.hex_95.Thm_Kyprianou_Ch06_WorkerC1_finiteGridResidualMaximalBound
import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.countableGridResidualMaximalBound
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] (F : NNReal → MeasurableSpace Omega)
    (hF : Monotone F) (hLe : ∀ t, F t ≤ (inferInstance : MeasurableSpace Omega))
    (Z : NNReal → Omega → Real) (V : Omega → Real)
    (hZ : ∀ t, Measurable[F t] (Z t)) (hZi : ∀ t, Integrable (Z t) P)
    (hVi : Integrable V P) (a e : Real) (ha : 0 ≤ a) (he : a < e)
    (hEst : ∀ t E, MeasurableSet[F t] E →
      |∫ w in E, Z t w ∂P| ≤ (∫ w in E, |V w| ∂P) + a * P.real E)
    (samples : Nat → NNReal) :
    (e-a) * P.real {w | ∃ i : Nat, e < Z (samples i) w} ≤
      ∫ w, |V w| ∂P := by
  sorry
