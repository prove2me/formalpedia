-- Prove2me | Theorems.hex_84.hex_56.Thm_Kyprianou_Ch06_WorkerC3_commonClockInverseStoppedContactVersionWithoutCompleteness
-- name    : Kyprianou.Ch06.WorkerC3.commonClockInverseStoppedContactVersionWithoutCompleteness
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:58:36.157133+00:00
-- url     : https://prove2.me/theorems/8456ca23-761a-50b7-8ae4-2287f7cc7303
-- title:
--   Inverse of the sum of continuous maximum clocks has a contact stopping-time version without completeness
-- statement:
--   For two continuous local times at the same running maximum, the strict inverse of their sum has a stopping-time version in the right-continuous enlargement of the original filtration. The version equals the pathwise inverse almost surely and, whenever finite, occurs at a maximum contact. No completeness assumption is required.
-- source:
--   Kyprianou (2006), Chapter 6, Theorems 6.7–6.8; inverse local-time construction.

import Theorems.hex_ad.hex_cf.Thm_Kyprianou_Ch06_WorkerC3_rawFiltrationRightEnvelope
import Theorems.hex_89.hex_e9.Thm_Kyprianou_Ch06_WorkerC_inverseClockStopVersionWithoutCompleteness
import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
import Theorems.hex_ab.hex_f5.Thm_Kyprianou_Ch06_WorkerC_continuousInverseContact
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Measure.Support
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch06
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC3.commonClockInverseStoppedContactVersionWithoutCompleteness {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L L' : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hF : IsFiltration F)
    (hL : IsContinuousLocalTimeAtMaximum P F X L)
    (hL' : IsContinuousLocalTimeAtMaximum P F X L') (r : NNReal) :
    let G (t : NNReal) := ⨅ u : {u : NNReal // t < u}, F u.val
    let C (t : NNReal) (w : Omega) := L t w + L' t w
    ∃ T : Omega → WithTop NNReal,
      IsStopTime G T ∧
      (∀ᵐ w ∂P, T w = inverseLocalTime C r w) ∧
      P {w | T w ≠ ⊤ ∧ X ((T w).untopD 0) w ≠
        runningMaximum X ((T w).untopD 0) w} = 0 := by
  sorry
