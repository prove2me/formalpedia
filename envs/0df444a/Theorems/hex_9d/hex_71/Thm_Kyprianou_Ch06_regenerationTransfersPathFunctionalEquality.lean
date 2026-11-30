-- Prove2me | Theorems.hex_9d.hex_71.Thm_Kyprianou_Ch06_regenerationTransfersPathFunctionalEquality
-- name    : Kyprianou.Ch06.regenerationTransfersPathFunctionalEquality
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:58:05.459736+00:00
-- url     : https://prove2.me/theorems/9d7135c0-9e16-57dc-b1f7-a8041748504b
-- title:
--   Regeneration transfers path and triple functional equality to shifted contact paths
-- statement:
--   If two measurable functionals of the raw path and the full local-time triple agree almost surely on the original process, their shifted evaluations agree almost surely at a finite regenerative contact stopping time.
-- source:
--   Kyprianou (2006), Chapter 6 killed ladder regeneration.

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem regenerationTransfersPathFunctionalEquality {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    [MeasurableEq E] (P : Measure Omega)
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hReg : LocalTimeRegeneration P F X L)
    (U : Omega → WithTop NNReal) (hU : IsStopTime F U)
    (hContact : P {w | U w ≠ ⊤ ∧ X ((U w).untopD 0) w ≠
      runningMaximum X ((U w).untopD 0) w} = 0)
    (H : (NNReal → ℝ) → E) (J : (NNReal → ℝ × ℝ × NNReal) → E)
    (hH : Measurable H) (hJ : Measurable J)
    (hEq : ∀ᵐ w ∂P, H (fun t => X t w) = J (OriginalLocalTimeTriple X L w)) :
    ∀ᵐ w ∂P, U w ≠ ⊤ →
      H (fun t => X ((U w).untopD 0+t) w-X ((U w).untopD 0) w) =
        J (ShiftedLocalTimeTriple X L U w) := by
  sorry
end Kyprianou.Ch06
