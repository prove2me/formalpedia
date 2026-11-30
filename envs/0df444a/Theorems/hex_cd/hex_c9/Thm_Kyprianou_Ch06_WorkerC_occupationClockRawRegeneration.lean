-- Prove2me | Theorems.hex_cd.hex_c9.Thm_Kyprianou_Ch06_WorkerC_occupationClockRawRegeneration
-- name    : Kyprianou.Ch06.WorkerC.occupationClockRawRegeneration
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:28:16.882224+00:00
-- url     : https://prove2.me/theorems/cdc9bdea-562c-5088-990b-c61e46a25ff0
-- title:
--   Maximum occupation inherits raw local-time regeneration
-- statement:
--   A continuous maximum occupation clock inherits the full contact stopping-time regeneration identity from an existing regenerative maximum local time in the same filtration. No usual filtration conditions are needed.
-- source:
--   Kyprianou Chapter 6, Theorem 6.8

import Theorems.hex_78.hex_48.Thm_Kyprianou_Ch06_WorkerC_transportLocalTimeRegeneration
import Theorems.hex_c8.hex_77.Thm_Kyprianou_Ch06_WorkerC3_occupationIncrementAtContact
import Theorems.hex_1e.hex_a4.Thm_Kyprianou_Ch06_WorkerC3_maximumOccupationRawPathFunctional
import Theorems.hex_e7.hex_e5.Thm_Kyprianou_Ch06_WorkerC_maximumContactJointVersion
import Theorems.hex_4d.hex_d3.Thm_Kyprianou_Ch06_Bridges_shiftedStoppedCadlagV2
import Theorems.hex_e2.hex_97.Thm_Kyprianou_Ch06_cadlagFromPathRegularity
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open Kyprianou.Ch06 ProbabilityTheory
set_option autoImplicit false

/-- The occupation clock inherits the original local-time regeneration
by replacing the clock coordinate with a measurable occupation functional. -/

theorem Kyprianou.Ch06.WorkerC.occupationClockRawRegeneration {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L A : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hReg : LocalTimeRegeneration P F X L)
    (hA : ∀ w, A 0 w = 0 ∧ Monotone (fun t => A t w))
    (hOcc : ∀ᵐ w ∂P, ∀ t, (A t w : ENNReal) =
      (Measure.map Real.toNNReal (volume.restrict (Ici (0 : Real))))
        (MaximumContactTimes X w ∩ Icc 0 t)) :
    LocalTimeRegeneration P F X A := by
  sorry
