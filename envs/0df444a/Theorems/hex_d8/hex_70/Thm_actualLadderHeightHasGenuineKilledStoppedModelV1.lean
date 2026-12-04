-- Prove2me | Theorems.hex_d8.hex_70.Thm_actualLadderHeightHasGenuineKilledStoppedModelV1
-- name    : actualLadderHeightHasGenuineKilledStoppedModelV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T16:39:45.006655+00:00
-- url     : https://prove2.me/theorems/d870170f-0a1f-5a67-bf5f-8d11b68043db
-- title:
--   The actual regular ladder height has an independently killed subordinator model
-- statement:
--   For a Lévy process equipped with a compatible regular local time at its maximum, the actual stopped ladder-height path has the same law as an increasing Lévy process stopped at an independent exponential lifetime, allowing no killing. The unkilled height starts at zero, has almost surely right-continuous paths, and carries a scalar Lévy triplet with the corresponding defective Laplace transform.
-- source:
--   Kyprianou (2006), Chapter 7, Lemma 7.10 proof

import Mathlib
import Theorems.hex_ea.hex_d1.Thm_realKilledLaplaceTripletOfNNRealHeightV1
import Theorems.hex_ea.hex_6a.Thm_Kyprianou_Ch06_Bridges_subordinatorToPublished
import Theorems.hex_3a.hex_89.Thm_Kyprianou_Ch06_WorkerC_jointKilledCylinderMeasureExt
import Theorems.hex_e1.hex_ef.Thm_Kyprianou_Ch06_ascendingLadderSubordinatorDichotomyV3
import Theorems.hex_97.hex_d5.Thm_Kyprianou_Ch06_Bridges_bivariateProjectionSubordinator
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem actualLadderHeightHasGenuineKilledStoppedModelV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (F : NNReal → MeasurableSpace Ω)
    (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hC : ∀ (t : NNReal) (A : Set Ω), P A = 0 → MeasurableSet[F t] A)
    (hA : ∀ t : NNReal, Measurable[F t] (X t))
    (hI : ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set ℝ) (B : Set Ω),
      (∀ i, MeasurableSet (A i)) → MeasurableSet[F s] B →
      P {w | w ∈ B ∧ ∀ i, X (s + times i) w - X s w ∈ A i} =
        P B * P {w | ∀ i, X (times i) w ∈ A i}) :
    let D := fun w => sSup ((fun t : NNReal => (L t w : WithTop NNReal)) '' univ)
    let H := fun t w => (runningMaximum X ((inverseLocalTime L t w).untopD 0) w).toNNReal
    let K := fun w => (D w,fun t : NNReal => if (t : WithTop NNReal) < D w then
      (H t w : WithTop NNReal) else ⊤)
    Measurable K ∧
    ∃ (Ω' : Type) (m' : MeasurableSpace Ω'),
      letI : MeasurableSpace Ω' := m'
      ∃ (Q : Measure Ω') (hQ : IsProbabilityMeasure Q),
        letI : IsProbabilityMeasure Q := hQ
        ∃ (G : NNReal → Ω' → NNReal) (E : Ω' → WithTop NNReal)
          (η d : ℝ) (Pi : Measure ℝ) (Φ : ℝ → ℝ),
          IsKilledSubordinator Q (fun t w => (G t w : ℝ)) E η ∧
          IsKilledLaplaceTriplet η d Pi Φ ∧
          (∀ (t : NNReal) (q : ℝ), 0 ≤ q →
            (∫ w, Real.exp (-q * (G t w : ℝ)) ∂Q) = Real.exp (-(t : ℝ) * (Φ q-η))) ∧
          (∀ w, G 0 w = 0) ∧
          (∀ᵐ w ∂Q, ∀ t, ContinuousWithinAt (fun u => G u w) (Ici t) t) ∧
          let K' := fun w => (E w,fun t : NNReal => if (t : WithTop NNReal) < E w then
            (G t w : WithTop NNReal) else ⊤)
          Measurable K' ∧ P.map K = Q.map K' := by sorry
