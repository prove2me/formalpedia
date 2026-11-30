-- Prove2me | Theorems.hex_72.hex_2d.Thm_Kyprianou_Ch06_commonDelayedMeshRewardMeanVariance
-- name    : Kyprianou.Ch06.commonDelayedMeshRewardMeanVariance
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:11:47.68029+00:00
-- url     : https://prove2.me/theorems/722db885-873c-4fbc-8735-5fe96e4bbef5
-- title:
--   Mean and variance of a clipped delayed-contact reward on a prescribed mesh
-- statement:
--   For a continuous admissible local-time clock, a prescribed separated greedy stopping mesh yields a reward sum with expectation equal to its explicit contact-count compensator, bounded variance, and the pathwise sandwich bounds.
-- source:
--   Kyprianou (2006), Chapter 6 local-time uniqueness via common contact meshes.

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
theorem commonDelayedMeshRewardMeanVariance {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0)
    (r d : NNReal) (hd : d ≤ 1) (N : ℕ) (hN : r+d ≤ (N:NNReal)*d)
    (delta : ℝ) (hdelta : 0 ≤ delta)
    (hInt : Integrable (fun w => (L (r+1) w:ℝ)) P)
    (T : ℕ → Omega → WithTop NNReal)
    (hT : ∀ i, IsStopTime F (T i))
    (hT0 : T 0 = (fun _ => 0))
    (hsep : ∀ i w, T i w+(d:WithTop NNReal) ≤ T (i+1) w)
    (hrec : ∀ᵐ w ∂P, ∀ i, T (i+1) w = if T i w = ⊤ then ⊤ else
        inverseLocalTime L (L ((T i w).untopD 0+d) w) w) :
    let a := ∫ w, min delta (L d w:ℝ) ∂P
    let f (w : Omega) := ∑ i ∈ Finset.range N, if T i w ≤ (r:WithTop NNReal) then a else 0
    ∃ Z : Omega → ℝ,
      Measurable Z ∧ Integrable (fun w => (f w-Z w)^2) P ∧
      (∫ w, (f w-Z w)^2 ∂P) ≤ delta * ∫ w, (L (r+1) w:ℝ) ∂P ∧
      (∫ w, f w ∂P) = ∫ w, Z w ∂P ∧
      ∀ᵐ w ∂P, 0 ≤ Z w ∧ Z w ≤ (L (r+d) w:ℝ) ∧
        ((∀ a : NNReal, a ≤ r →
           (L (a+d) w:ℝ)-(L a w:ℝ) ≤ delta) → (L r w:ℝ) ≤ Z w) := by
  sorry
end Kyprianou.Ch06
