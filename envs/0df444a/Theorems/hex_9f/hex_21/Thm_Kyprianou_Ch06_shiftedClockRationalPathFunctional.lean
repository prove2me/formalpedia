-- Prove2me | Theorems.hex_9f.hex_21.Thm_Kyprianou_Ch06_shiftedClockRationalPathFunctional
-- name    : Kyprianou.Ch06.shiftedClockRationalPathFunctional
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:27:42.151095+00:00
-- url     : https://prove2.me/theorems/9f219385-8c62-5cc2-b5b9-c2803eaa6cfd
-- title:
--   Regeneration transfers rational clock path functionals to contact shifts
-- statement:
--   At a finite maximum contact stopping time, the increment of continuous local time at every nonnegative rational offset agrees almost surely with the same measurable functional of the shifted Lévy path as for the original clock, by the original regeneration law.
-- source:
--   Kyprianou (2006), Chapter 6 killed ladder regeneration.

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem shiftedClockRationalPathFunctional {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hReg : LocalTimeRegeneration P F X L)
    (hzero : ∀ᵐ w ∂P, L 0 w = 0)
    (U : Omega → WithTop NNReal) (hU : IsStopTime F U)
    (hContact : P {w | U w ≠ ⊤ ∧ X ((U w).untopD 0) w ≠
      runningMaximum X ((U w).untopD 0) w} = 0)
    (f : ℚ≥0 → (NNReal → ℝ) → NNReal)
    (hf : ∀ q, Measurable (f q))
    (hEq : ∀ q : ℚ≥0, ∀ᵐ w ∂P, L (q:NNReal) w = f q (fun u => X u w)) :
    ∀ᵐ w ∂P, U w ≠ ⊤ → ∀ q : ℚ≥0,
      L ((U w).untopD 0+(q:NNReal)) w - L ((U w).untopD 0) w =
      f q (fun u => X ((U w).untopD 0+u) w-X ((U w).untopD 0) w) := by
  sorry
end Kyprianou.Ch06
