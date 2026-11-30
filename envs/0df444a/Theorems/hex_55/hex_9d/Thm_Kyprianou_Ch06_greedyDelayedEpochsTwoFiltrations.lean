-- Prove2me | Theorems.hex_55.hex_9d.Thm_Kyprianou_Ch06_greedyDelayedEpochsTwoFiltrations
-- name    : Kyprianou.Ch06.greedyDelayedEpochsTwoFiltrations
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:46:53.679512+00:00
-- url     : https://prove2.me/theorems/559d9f8e-9c78-5c9f-984e-590584627195
-- title:
--   Greedy delayed epochs have clock and observable filtration versions
-- statement:
--   The greedy delayed inverse epochs admit increasing stopping-time versions in the original clock filtration and versions in any right-continuous filtration observing deterministic delayed contacts. These versions coincide almost surely and obey the delayed inverse recursion.
-- source:
--   Kyprianou (2006), Chapter 6 killed ladder regeneration.

import Theorems.hex_0d.hex_00.Thm_Kyprianou_Ch06_randomDelayedInverseStoppingTimeModification
import Theorems.hex_1a.hex_65.Thm_Kyprianou_Ch06_randomStrictDelayedContactStoppingTime
import Theorems.hex_b2.hex_63.Thm_Kyprianou_Ch06_delayedInverseIsFirstStrictContact
import Theorems.hex_12.hex_61.Thm_AvramDividend_Classical_nnreal_stopping_time_add_const
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem greedyDelayedEpochsTwoFiltrations {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F G : NNReal → MeasurableSpace Omega)
    (hF : IsFiltration F) (hFR : IsRightContinuousFiltration F)
    (hG : IsFiltration G) (hGR : IsRightContinuousFiltration G)
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hA : ∀ t, @Measurable Omega NNReal (F t) inferInstance (L t))
    (hp : ∀ᵐ w ∂P, Monotone (fun t => L t w) ∧
      Continuous (fun t => L t w) ∧ HasLocalTimeSupportAtMaximum X L w)
    (hC : ∀ a : NNReal, IsStopTime G (fun w =>
      sInf ((fun t : NNReal => (t:WithTop NNReal)) ''
        {t | a ≤ t ∧ t ∈ MaximumContactTimes X w})))
    (d : NNReal) :
    ∃ T U : ℕ → Omega → WithTop NNReal,
      (∀ n, IsStopTime F (T n)) ∧ (∀ n, IsStopTime G (U n)) ∧
      T 0 = (fun _ => 0) ∧ U 0 = (fun _ => 0) ∧
      (∀ n w, T n w+(d:WithTop NNReal) ≤ T (n+1) w) ∧
      ∀ᵐ w ∂P, (∀ n, T n w = U n w) ∧
        ∀ n, T (n+1) w = if T n w = ⊤ then ⊤ else
          inverseLocalTime L (L ((T n w).untopD 0+d) w) w := by
  sorry
end Kyprianou.Ch06
