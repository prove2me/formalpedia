-- Prove2me | Theorems.hex_9b.hex_ae.Thm_Kyprianou_Ch06_WorkerC1_nontrivialFlatRegenerativeClockImmediateIncrease
-- name    : Kyprianou.Ch06.WorkerC1.nontrivialFlatRegenerativeClockImmediateIncrease
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:14:36.367+00:00
-- url     : https://prove2.me/theorems/9bae6fd1-3dd5-55d4-81fc-9108c63f9dd6
-- title:
--   Nontrivial flat regenerative clocks increase immediately from zero
-- statement:
--   A nontrivial adapted continuous increasing clock initially zero, constant on contact-free intervals and satisfying the full stopped regeneration law, increases immediately from zero almost surely.
-- source:
--   Regenerative local time construction, Kyprianou (2006), Theorem 6.7.

import Theorems.hex_89.hex_e9.Thm_Kyprianou_Ch06_WorkerC_inverseClockStopVersionWithoutCompleteness
import Theorems.hex_a2.hex_d4.Thm_Kyprianou_Ch06_WorkerC_continuousClockInverseInterval
import Theorems.hex_b5.hex_ac.Thm_Kyprianou_Ch06_WorkerC1_firstIncreaseFromFlatClockIsContact
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.nontrivialFlatRegenerativeClockImmediateIncrease
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (L : NNReal → Omega → NNReal)
    (hL : ∀ t, Measurable[F t] (L t))
    (hpaths : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧
      Monotone (fun t => L t w) ∧ L 0 w = 0 ∧
      ∀ a b : NNReal, a ≤ b →
        MaximumContactTimes X w ∩ Ioc a b = ∅ → L a w = L b w)
    (hNontrivial : ∃ t, 0 < P {w | L t w ≠ 0})
    (hReg : LocalTimeRegeneration P F X L) :
    ∀ᵐ w ∂P, ∀ t : NNReal, 0 < t → 0 < L t w := by
  sorry
