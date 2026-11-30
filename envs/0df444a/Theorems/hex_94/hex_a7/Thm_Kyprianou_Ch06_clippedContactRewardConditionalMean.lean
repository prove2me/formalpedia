-- Prove2me | Theorems.hex_94.hex_a7.Thm_Kyprianou_Ch06_clippedContactRewardConditionalMean
-- name    : Kyprianou.Ch06.clippedContactRewardConditionalMean
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:59:19.724995+00:00
-- url     : https://prove2.me/theorems/94a75553-8eb8-5e7a-a707-ea96d31bb4ee
-- title:
--   Clipped contact reward and its predictable conditional mean
-- statement:
--   At successive contact stopping times separated by a deterministic delay, a clipped local-time increment has a bounded observable version whose conditional mean is the fresh clipped mean on the event that the starting contact occurs by the horizon.
-- source:
--   Kyprianou (2006), Chapter 6 killed ladder regeneration.

import Theorems.hex_6a.hex_61.Thm_Kyprianou_Ch06_earlierStoppedClockEvaluationObservableVersion
import Theorems.hex_12.hex_61.Thm_AvramDividend_Classical_nnreal_stopping_time_add_const
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem clippedContactRewardConditionalMean {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega) (hF : IsFiltration F)
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hA : ∀ t, @Measurable Omega NNReal (F t) inferInstance (L t))
    (hpath : ∀ᵐ w ∂P, Monotone (fun t => L t w) ∧
      Continuous (fun t => L t w) ∧ L 0 w = 0)
    (hreg : LocalTimeRegeneration P F X L)
    (T U : Omega → WithTop NNReal) (hT : IsStopTime F T) (hU : IsStopTime F U)
    (hcontact : P {w | T w ≠ ⊤ ∧ X ((T w).untopD 0) w ≠
      runningMaximum X ((T w).untopD 0) w} = 0)
    (d r : NNReal) (hTU : ∀ w, T w+(d:WithTop NNReal) ≤ U w)
    (delta : ℝ) (hdelta : 0 ≤ delta) :
    let G := InformationAtStop F T ⊓ m
    let H := InformationAtStop F U ⊓ m
    let a := ∫ w, min delta (L d w:ℝ) ∂P
    let C (w : Omega) := if T w ≤ (r:WithTop NNReal) then a else 0
    G ≤ H ∧ @Measurable Omega ℝ G inferInstance C ∧
    (∀ w, 0 ≤ C w ∧ C w ≤ delta) ∧
    ∃ Y : Omega → ℝ,
      @Measurable Omega ℝ H inferInstance Y ∧ (∀ w, 0 ≤ Y w ∧ Y w ≤ delta) ∧
      (Y =ᵐ[P] fun w => if T w ≤ (r:WithTop NNReal) then
        min delta ((L ((T w).untopD 0+d) w:ℝ)-(L ((T w).untopD 0) w:ℝ)) else 0) ∧
      P[Y | G] =ᵐ[P] C := by
  sorry
end Kyprianou.Ch06
