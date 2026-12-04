-- Prove2me | Theorems.hex_76.hex_a0.Thm_actualSurvivingCappedChronologicalLadderHasEventuallyCappedHeightGridV1
-- name    : actualSurvivingCappedChronologicalLadderHasEventuallyCappedHeightGridV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T06:07:59.314725+00:00
-- url     : https://prove2.me/theorems/76a0a6bd-a7f2-5f7c-803c-bd9c9aeacc1c
-- title:
--   Actual surviving ladder height has eventually bounded equal-grid increments
-- statement:
--   A càdlàg path with nonnegative bound K on its upward chronological jumps and an admissible-support nondecreasing clock has a monotone surviving height prefix. At any surviving ladder time T, for all sufficiently fine equal partitions of [0,T], every height increment is at most 2K+1. This is a deterministic path statement.
-- source:
--   Kyprianou (2006), Exercise 7.1(i), moments of the surviving ladder height

import Theorems.hex_33.hex_ba.Thm_survivingActualLadderHeightJumpBoundByTwoChronologicalJumpCapsV1
import Theorems.hex_36.hex_3e.Thm_Kyprianou_Ch06_WorkerC_boundedLadderPathCadlag
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem actualSurvivingCappedChronologicalLadderHasEventuallyCappedHeightGridV1
    {Omega : Type} (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal) (w : Omega)
    (hX0 : X 0 w = 0)
    (hPath : ∀ t : NNReal, ContinuousWithinAt (fun r => X r w) (Ici t) t ∧
      (t = 0 ∨ ∃ z : ℝ, Tendsto (fun r => X r w) (nhdsWithin t (Iio t)) (𝓝 z)))
    (hL : HasLocalTimeSupportAtMaximum X L w) (hLm : Monotone (fun t => L t w))
    (K : ℝ) (hK : 0 ≤ K)
    (hJump : ∀ t, 0 < t → ∀ z : ℝ,
      Tendsto (fun r => X r w) (nhdsWithin t (Iio t)) (𝓝 z) → X t w ≤ z+K)
    (T : NNReal) (hFin : inverseLocalTime L T w ≠ ⊤) :
    let Y (t : NNReal) := runningMaximum X ((inverseLocalTime L t w).untopD 0) w
    Monotone (fun t => Y (min t T)) ∧
    (∀ᶠ n : ℕ in atTop, ∀ i < n+1,
      Y (((i+1:ℕ):NNReal)*(T/((n+1:ℕ):NNReal))) -
        Y ((i:NNReal)*(T/((n+1:ℕ):NNReal))) ≤ 2*K+1) := by sorry
