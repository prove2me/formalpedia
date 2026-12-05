-- Prove2me | Theorems.hex_a2.hex_ad.Thm_Kyprianou_Ch08_StageB_actual_clock_killed_creeping_renewal
-- name    : Kyprianou.Ch08.StageB.actual_clock_killed_creeping_renewal
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:19:04.759118+00:00
-- url     : https://prove2.me/theorems/a2ada05a-7aa2-5074-bbf2-76083edd688d
-- title:
--   Actual killed ladder triplet and creeping renewal identity
-- statement:
--   The actual zero-calendar inverse clock has the scalar Laplace triplet of its genuine killed height model. When that triplet has positive spatial drift d, the real source creeping function is continuous on positive heights, tends to one at zero, and has Laplace transform d/K(β) for positive β.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Theorems.hex_d8.hex_70.Thm_actualLadderHeightHasGenuineKilledStoppedModelV1
import Theorems.hex_2b.hex_4b.Thm_creepingProbabilityEqualsActualKilledLadderHeightV1
import Theorems.hex_06.hex_0f.Thm_stoppedHeightLawDeterminesCreepingProbabilityV1
import Theorems.hex_36.hex_3e.Thm_Kyprianou_Ch06_WorkerC_boundedLadderPathCadlag
import Theorems.hex_27.hex_b3.Thm_Kyprianou_Ch06_WorkerC_ladderStartsAtZeroIncludingKilling
import Theorems.hex_0c.hex_09.Thm_Kyprianou_Ch05_WorkerF_killedLeftLimitVersionExists
import Theorems.hex_8b.hex_3a.Thm_Kyprianou_Ch08_StageB_actual_stopped_height_identifies_zero_calendar_exponent
import Theorems.hex_d2.hex_47.Thm_Kyprianou_Ch05_positive_drift_killed_creeping_continuity_laplace

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal ENNReal

/-- The actual killed height law gives the clock's genuine scalar triplet.
When its spatial drift is positive, it also gives exact interior contact
probabilities and their Laplace transform on the original path. -/

theorem Kyprianou.Ch08.StageB.actual_clock_killed_creeping_renewal {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (F : ℝ≥0 → MeasurableSpace Ω) (L : ℝ≥0 → Ω → ℝ≥0)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hC : ∀ t (A : Set Ω), P A = 0 → MeasurableSet[F t] A)
    (hA : ∀ t, Measurable[F t] (X t))
    (hI : ∀ (s : ℝ≥0) (n : ℕ) (times : Fin n → ℝ≥0) (A : Fin n → Set ℝ) (B : Set Ω),
      (∀ i, MeasurableSet (A i)) → MeasurableSet[F s] B →
      P {w | w ∈ B ∧ ∀ i, X (s + times i) w - X s w ∈ A i} =
        P B * P {w | ∀ i, X (times i) w ∈ A i})
    (κ : ℝ → ℝ)
    (hClock : ∀ β : ℝ, 0 ≤ β →
      (∫ z, let t := inverseLocalTime L 1 z
        if t = ⊤ then (0 : ℝ) else Real.exp (-β * runningMaximum X (t.untopD 0) z) ∂P)
        = Real.exp (-κ β))
    (hMax : ∀ᵐ w ∂P, ∀ t, 0 ≤ runningMaximum X t w) :
    let p := creepingProbability P X (fun _ => (⊤ : WithTop ℝ≥0))
    ∃ (η d : ℝ) (Pi : Measure ℝ), IsKilledLaplaceTriplet η d Pi κ ∧
      (0 < d → ContinuousOn p (Ioi 0) ∧ Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
        ∀ β : ℝ, 0 < β →
          IntegrableOn (fun a => Real.exp (-β * a) * p a) (Ioi 0) ∧
          (∫ a in Ioi (0 : ℝ), Real.exp (-β * a) * p a ∂volume) = d / κ β) := by sorry
