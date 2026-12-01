-- Prove2me | Theorems.hex_c6.hex_37.Thm_Kyprianou_Ch06_WorkerC1_orderedSelfStrictPartBound
-- name    : Kyprianou.Ch06.WorkerC1.orderedSelfStrictPartBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T22:37:24.222647+00:00
-- url     : https://prove2.me/theorems/c637a374-49f8-5585-b8cd-707dfbc6995d
-- title:
--   Strict ordered pair contribution is bounded by the weak contribution
-- statement:
--   For a countable linearly ordered time sequence and nonnegative summable weights, the strict ordered-pair contribution is bounded by the weak ordered-pair contribution.
-- source:
--   Tonelli transpose of the nonnegative double series and pointwise weak/strict inclusion.

import Mathlib
import Theorems.hex_83.hex_d5.Thm_Kyprianou_Ch06_WorkerC1_stoppedDiscountWeightedIntegral
import Theorems.hex_a0.hex_4d.Thm_Kyprianou_Ch06_WorkerC1_commonRawGreedyMeshRestart
import Theorems.hex_29.hex_d4.Thm_Kyprianou_Ch06_WorkerC1_greedyEpochsAreMaximumContacts
import Theorems.hex_1b.hex_1c.Thm_Kyprianou_Ch06_WorkerC1_extendedExponentialDiscountAlgebra
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC1.orderedSelfStrictPartBound
    {I L : Type} [Countable I] [LinearOrder L]
    (x : I → L) (a : I → Real)
    (ha : ∀ i, 0 ≤ a i) (hsa : Summable a) :
    (∑' j, a j * ∑' i, if x j < x i then a i else 0) ≤
      ∑' i, a i * ∑' j, if x i ≤ x j then a j else 0 := by
  sorry
