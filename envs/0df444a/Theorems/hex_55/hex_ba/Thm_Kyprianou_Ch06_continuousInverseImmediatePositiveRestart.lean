-- Prove2me | Theorems.hex_55.hex_ba.Thm_Kyprianou_Ch06_continuousInverseImmediatePositiveRestart
-- name    : Kyprianou.Ch06.continuousInverseImmediatePositiveRestart
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:35:30.387529+00:00
-- url     : https://prove2.me/theorems/55baba08-9dd2-5850-93aa-292ddc9de46a
-- title:
--   Positive increments following a finite continuous inverse epoch
-- statement:
--   At each fixed finite inverse-clock epoch the process is at the running maximum and has positive increments arbitrarily close after that epoch, under positive regularity and completeness.
-- source:
--   Kyprianou (2006), Definition 6.1 and Exercise 6.6.

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch06
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem continuousInverseImmediatePositiveRestart {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ t A, P A = 0 → @MeasurableSet Omega (F t) A)
    (hreg : IsRegularFor P X 0 (Ici 0))
    (hOpen : ∀ᵐ w ∂P, firstEntranceTime X 0 (Ioi (0:ℝ)) w = 0)
    (hpath : ∀ᵐ w ∂P, (∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t) ∧
      ∀ t, BddAbove ((fun u => X u w) '' Icc 0 t))
    (s : NNReal) :
    ∀ᵐ w ∂P, inverseLocalTime L s w ≠ ⊤ →
      let t := (inverseLocalTime L s w).untopD 0
      X t w = runningMaximum X t w ∧
        ∀ eps : NNReal, 0 < eps → ∃ r : NNReal, r < eps ∧ X t w < X (t+r) w := by
  sorry
end Kyprianou.Ch06
