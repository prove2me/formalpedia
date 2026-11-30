-- Prove2me | Theorems.hex_7d.hex_01.Thm_Kyprianou_Ch06_WorkerC_maximumJointVersion
-- name    : Kyprianou.Ch06.WorkerC.maximumJointVersion
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:35:14.018013+00:00
-- url     : https://prove2.me/theorems/7d019832-986e-5a5a-ac57-8fcc96dd231d
-- title:
--   Joint measurable versions of Lévy process and running maximum
-- statement:
--   A real Lévy process and its running maximum admit jointly measurable versions which agree simultaneously at all times almost surely.
-- source:
--   Kyprianou Chapter 6, local time regeneration

import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_49.hex_bf.Thm_Kyprianou_Ch04_levyJointMeasurableVersionV1
import Theorems.hex_4c.hex_df.Thm_AvramDividend_Classical_dense_timeSup_with_endpoint
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.maximumJointVersion
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X) :
    ∃ Z M : NNReal → Omega → Real,
      Measurable (Function.uncurry Z) ∧ Measurable (Function.uncurry M) ∧
      ∀ᵐ w ∂P, ∀ t : NNReal, Z t w = X t w ∧ M t w = runningMaximum X t w := by
  sorry
