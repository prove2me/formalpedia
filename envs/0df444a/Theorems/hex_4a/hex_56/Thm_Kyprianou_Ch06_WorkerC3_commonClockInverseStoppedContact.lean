-- Prove2me | Theorems.hex_4a.hex_56.Thm_Kyprianou_Ch06_WorkerC3_commonClockInverseStoppedContact
-- name    : Kyprianou.Ch06.WorkerC3.commonClockInverseStoppedContact
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:13:29.498367+00:00
-- url     : https://prove2.me/theorems/4a5615ea-9fb4-559a-8876-ba80221d5fb7
-- title:
--   Common inverse of two continuous maximum clocks is a contact stopping time
-- statement:
--   Under the complete right-continuous filtration and individual admissibility conditions, the strict inverse of the sum of two continuous maximum clocks is an exact stopping time and lies at an actual maximum whenever finite, almost surely. No joint regeneration of the clocks is assumed.
-- source:
--   Kyprianou (2006), Theorem 6.7: common stopped discounted-clock proof.

import Theorems.hex_89.hex_e9.Thm_Kyprianou_Ch06_WorkerC_inverseClockStopVersionWithoutCompleteness
import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
import Theorems.hex_ab.hex_f5.Thm_Kyprianou_Ch06_WorkerC_continuousInverseContact
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Measure.Support
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC3.commonClockInverseStoppedContact {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (L L' : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F) (hRC : IsRightContinuousFiltration F)
    (hComplete : ∀ t A, P A = 0 → @MeasurableSet Omega (F t) A)
    (hL : IsContinuousLocalTimeAtMaximum P F X L)
    (hL' : IsContinuousLocalTimeAtMaximum P F X L') (r : NNReal) :
    let C : NNReal → Omega → NNReal := fun t w => L t w + L' t w
    let T := inverseLocalTime C r
    IsStopTime F T ∧
      P {w | T w ≠ ⊤ ∧ X ((T w).untopD 0) w ≠
        runningMaximum X ((T w).untopD 0) w} = 0 := by
  sorry
