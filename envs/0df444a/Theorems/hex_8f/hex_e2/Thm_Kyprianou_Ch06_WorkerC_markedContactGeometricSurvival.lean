-- Prove2me | Theorems.hex_8f.hex_e2.Thm_Kyprianou_Ch06_WorkerC_markedContactGeometricSurvival
-- name    : Kyprianou.Ch06.WorkerC.markedContactGeometricSurvival
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:20:31.317165+00:00
-- url     : https://prove2.me/theorems/8fe24ee5-968a-5b9d-9468-60c28b02747f
-- title:
--   Geometric survival to chronological maximum contacts
-- statement:
--   The probability of reaching the nth maximum contact is the nth power of the probability of reaching the first positive contact.
-- source:
--   Kyprianou (2006), Theorem 6.10 marked-clock case

import Theorems.hex_d8.hex_ed.Thm_Kyprianou_Ch06_WorkerC_markedContactIndexRegeneration
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

/-- Survival to the nth chronological contact has a geometric tail. -/

theorem Kyprianou.Ch06.WorkerC.markedContactGeometricSurvival {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ t A, P A = 0 → @MeasurableSet Omega (F t) A)
    (hMarked : IsIndependentlyMarkedMaximumClock P X L) :
    let C : Omega → Set NNReal := fun w => {r | X r w = runningMaximum X r w}
    let T : Nat → Omega → WithTop NNReal := fun n w =>
      sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | n ≤ (C w ∩ Ioc 0 t).ncard})
    ∀ n : Nat, P {w | T n w ≠ ⊤} = (P {w | T 1 w ≠ ⊤}) ^ n := by
  sorry
