-- Prove2me | Theorems.hex_c1.hex_48.Thm_Kyprianou_Ch06_Bridges_stoppedRegenerationIncrementIdentityV2
-- name    : Kyprianou.Ch06.Bridges.stoppedRegenerationIncrementIdentityV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:46:04.946031+00:00
-- url     : https://prove2.me/theorems/c148bee8-2ee2-50b9-b254-7d6e6e3cf3e7
-- title:
--   Regeneration gives the stopped clock increment probability
-- statement:
--   Use a measurable cylinder on the third coordinate of the triple at one deterministic elapsed time and unfold the shifted and anchored clock definitions.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The full path regeneration law gives the scalar positive-increment
identity at every finite maximum-contact stopping time. -/
theorem Kyprianou.Ch06.Bridges.stoppedRegenerationIncrementIdentityV2 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (T : Omega → WithTop NNReal) (hReg : LocalTimeRegeneration P F X L)
    (hT : IsStopTime F T)
    (hContact : P {w | T w ≠ ⊤ ∧
      X ((T w).untopD 0) w ≠ runningMaximum X ((T w).untopD 0) w} = 0)
    (A : Set Omega) (hA : @MeasurableSet Omega (InformationAtStop F T) A)
    (u delta : NNReal) :
    P {w | T w ≠ ⊤ ∧ w ∈ A ∧
      delta ≤ L ((T w).untopD 0+u) w - L ((T w).untopD 0) w} =
    P {w | T w ≠ ⊤ ∧ w ∈ A} *
      P {w | delta ≤ L u w - L 0 w} := by
  sorry
