-- Prove2me | Theorems.hex_49.hex_1c.Thm_Kyprianou_Ch06_WorkerC1_residualGridTwoSidedTail
-- name    : Kyprianou.Ch06.WorkerC1.residualGridTwoSidedTail
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:20:22.632555+00:00
-- url     : https://prove2.me/theorems/491c5b5b-aee6-51cd-8095-cd573c3e08b8
-- title:
--   Two-sided countable-grid maximal bound from a residual L2 estimate
-- statement:
--   An adapted integrable real process with the residual integral estimate and a square-integrable terminal envelope has an absolute maximal crossing probability on a countable time grid bounded by twice the square root of the terminal second-moment budget divided by the threshold minus residual error.
-- source:
--   Regenerative contact mesh convergence, maximal tail estimate.

import Theorems.hex_bd.hex_e5.Thm_Kyprianou_Ch06_WorkerC1_countableGridResidualMaximalBound
import Theorems.hex_1d.hex_63.Thm_ProbabilityTheory_integral_abs_le_sqrt_integral_sq
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.residualGridTwoSidedTail
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (hF : Monotone F) (hLe : ∀ t, F t ≤ (inferInstance : MeasurableSpace Omega))
    (Z : NNReal → Omega → Real) (V : Omega → Real)
    (hZ : ∀ t, Measurable[F t] (Z t)) (hZi : ∀ t, Integrable (Z t) P)
    (hVm : Measurable V) (hVi : Integrable V P) (hVsq : Integrable (fun w => (V w)^2) P)
    (a e B : Real) (ha : 0 ≤ a) (he : a < e)
    (hB : (∫ w, (V w)^2 ∂P) ≤ B)
    (hEst : ∀ t E, MeasurableSet[F t] E →
      |∫ w in E, Z t w ∂P| ≤ (∫ w in E, |V w| ∂P) + a * P.real E)
    (samples : Nat → NNReal) :
    P {w | ∃ i : Nat, e < |Z (samples i) w|} ≤ ENNReal.ofReal (2 * Real.sqrt B / (e-a)) := by
  sorry
