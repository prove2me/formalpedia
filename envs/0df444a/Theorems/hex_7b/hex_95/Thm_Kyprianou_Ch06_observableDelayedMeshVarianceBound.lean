-- Prove2me | Theorems.hex_7b.hex_95.Thm_Kyprianou_Ch06_observableDelayedMeshVarianceBound
-- name    : Kyprianou.Ch06.observableDelayedMeshVarianceBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:03:14.795419+00:00
-- url     : https://prove2.me/theorems/7b95bae7-5621-5ffa-9737-14fb67ecf31c
-- title:
--   Observable delayed mesh approximates the continuous clock
-- statement:
--   For any observable filtration containing the delayed contact stopping times, a finite clipped delayed-contact reward mesh has an observable compensator and mean-square error at most the clipping bound times the expected clock at the enlarged horizon. Its sum bounds the clock from below whenever clipping is inactive and from above at the enlarged horizon.
-- source:
--   Kyprianou (2006), Chapter 6 killed ladder regeneration.

import Theorems.hex_94.hex_a7.Thm_Kyprianou_Ch06_clippedContactRewardConditionalMean
import Theorems.hex_55.hex_9d.Thm_Kyprianou_Ch06_greedyDelayedEpochsTwoFiltrations
import Theorems.hex_e6.hex_7d.Thm_Kyprianou_Ch06_delayedContactClippedRewardBounds
import Theorems.hex_61.hex_27.Thm_Kyprianou_Ch06_boundedPredictableRewardSumVariance
import Theorems.hex_ab.hex_f5.Thm_Kyprianou_Ch06_WorkerC_continuousInverseContact
import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem observableDelayedMeshVarianceBound {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F G : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0)
    (hG : IsFiltration G) (hGR : IsRightContinuousFiltration G)
    (hC : ∀ a : NNReal, IsStopTime G (fun w =>
      sInf ((fun t : NNReal => (t:WithTop NNReal)) ''
        {t | a ≤ t ∧ t ∈ MaximumContactTimes X w})))
    (r d : NNReal) (hd : d ≤ 1) (N : ℕ) (hN : r+d ≤ (N:NNReal)*d)
    (delta : ℝ) (hdelta : 0 ≤ delta)
    (hInt : Integrable (fun w => (L (r+1) w:ℝ)) P) :
    ∃ f Z : Omega → ℝ,
      @Measurable Omega ℝ (G r) inferInstance f ∧
      Measurable Z ∧ Integrable (fun w => (f w-Z w)^2) P ∧
      (∫ w, (f w-Z w)^2 ∂P) ≤ delta * ∫ w, (L (r+1) w:ℝ) ∂P ∧
      ∀ᵐ w ∂P, 0 ≤ Z w ∧ Z w ≤ (L (r+d) w:ℝ) ∧
        ((∀ a : NNReal, a ≤ r →
           (L (a+d) w:ℝ)-(L a w:ℝ) ≤ delta) → (L r w:ℝ) ≤ Z w) := by
  sorry
end Kyprianou.Ch06
