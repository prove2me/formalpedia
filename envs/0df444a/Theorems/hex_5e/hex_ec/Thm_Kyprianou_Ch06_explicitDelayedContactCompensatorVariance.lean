-- Prove2me | Theorems.hex_5e.hex_ec.Thm_Kyprianou_Ch06_explicitDelayedContactCompensatorVariance
-- name    : Kyprianou.Ch06.explicitDelayedContactCompensatorVariance
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:16:25.671378+00:00
-- url     : https://prove2.me/theorems/5eece0ee-e57a-59cc-ba5f-2485c9140ef0
-- title:
--   Common delayed contact count compensator and variance bound
-- statement:
--   A continuous admissible maximum clock has a clipped delayed-contact reward approximation whose compensator is the product of a deterministic expected clipped increment and a canonical count depending only on the path X and the delay. The squared error is bounded by the clipping level times the expected clock at the enlarged horizon.
-- source:
--   Kyprianou (2006), Chapter 6 killed ladder regeneration.

import Theorems.hex_94.hex_a7.Thm_Kyprianou_Ch06_clippedContactRewardConditionalMean
import Theorems.hex_55.hex_9d.Thm_Kyprianou_Ch06_greedyDelayedEpochsTwoFiltrations
import Theorems.hex_b2.hex_63.Thm_Kyprianou_Ch06_delayedInverseIsFirstStrictContact
import Theorems.hex_1a.hex_65.Thm_Kyprianou_Ch06_randomStrictDelayedContactStoppingTime
import Theorems.hex_12.hex_61.Thm_AvramDividend_Classical_nnreal_stopping_time_add_const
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
theorem explicitDelayedContactCompensatorVariance {Omega : Type} [m : MeasurableSpace Omega]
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
    let U : ℕ → Omega → WithTop NNReal := Nat.rec (fun _ => 0)
      (fun _ A w => sInf ((fun t : NNReal => (t:WithTop NNReal)) ''
        {t | A w+(d:WithTop NNReal) < (t:WithTop NNReal) ∧
          t ∈ MaximumContactTimes X w}))
    let a := ∫ w, min delta (L d w:ℝ) ∂P
    let f (w : Omega) := ∑ i ∈ Finset.range N, @ite ℝ (U i w ≤ (r:WithTop NNReal)) (Classical.propDecidable _) a 0
    ∃ Z : Omega → ℝ,
      @Measurable Omega ℝ (G r) inferInstance f ∧
      Measurable Z ∧ Integrable (fun w => (f w-Z w)^2) P ∧
      (∫ w, (f w-Z w)^2 ∂P) ≤ delta * ∫ w, (L (r+1) w:ℝ) ∂P ∧
      ∀ᵐ w ∂P, 0 ≤ Z w ∧ Z w ≤ (L (r+d) w:ℝ) ∧
        ((∀ a : NNReal, a ≤ r →
           (L (a+d) w:ℝ)-(L a w:ℝ) ≤ delta) → (L r w:ℝ) ≤ Z w) := by
  sorry
end Kyprianou.Ch06
