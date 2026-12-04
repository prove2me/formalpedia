-- Prove2me | Theorems.hex_65.hex_48.Thm_continuousAdmissibleClockFullScalarPastRegenerationV1
-- name    : continuousAdmissibleClockFullScalarPastRegenerationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:14:42.340562+00:00
-- url     : https://prove2.me/theorems/6548c52c-4228-59ee-a76c-c5b4f550a73b
-- title:
--   Scalar inverse time regenerates given its entire past
-- statement:
--   For a continuous admissible maximum clock, on survival the countable sequence of future inverse-time increments has the original defective law and is independent of every measurable test of the full preceding scalar inverse-time path. No adaptation of the position process to the supplied clock filtration is required.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.7

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_3d.hex_c7.Thm_Kyprianou_Ch06_WorkerC_continuousInverseSequenceRegenerationWithoutCompleteness
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic
open Set Filter MeasureTheory Kyprianou.Ch06
open scoped Topology NNReal ENNReal
set_option autoImplicit false

theorem continuousAdmissibleClockFullScalarPastRegenerationV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Ω) (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0)
    (s : NNReal) (A : Set ({r : NNReal // r ≤ s} → WithTop NNReal))
    (hA : MeasurableSet A) (q : Nat → NNReal) (B : Set (Nat → WithTop NNReal))
    (hB : MeasurableSet B) :
    let τ (s : NNReal) (w : Ω) := inverseLocalTime L s w
    let R (s : NNReal) (w : Ω) := (τ s w).untopD 0
    P {w | τ s w ≠ ⊤ ∧ (fun r : {r : NNReal // r ≤ s} => τ r w) ∈ A ∧
      (fun n => if τ (s+q n) w = ⊤ then ⊤ else (↑(R (s+q n) w - R s w): WithTop NNReal)) ∈ B} =
      P {w | τ s w ≠ ⊤ ∧ (fun r : {r : NNReal // r ≤ s} => τ r w) ∈ A} *
        P {w | (fun n => τ (q n) w) ∈ B} := by sorry
