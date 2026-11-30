-- Prove2me | Theorems.hex_d7.hex_0f.Thm_Kyprianou_Ch06_WorkerA_uniformSignedMarginalsForceBothRegular
-- name    : Kyprianou.Ch06.WorkerA.uniformSignedMarginalsForceBothRegular
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:22:20.815775+00:00
-- url     : https://prove2.me/theorems/d70fd5fa-19e0-4d03-b47f-8a0b0e6f214b
-- title:
--   Uniform positive and negative marginal masses force both open regularities
-- statement:
--   Uniformly positive marginal probability in both open half-lines contradicts the established small-marginal-mass consequence of irregularity. Reflecting the process proves negative regularity, since the entrance events agree exactly.
-- source:
--   Kyprianou (2006), Exercise 6.1, with Chapter 2 variation criterion and Chapter 4 drift identification.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.uniformSignedMarginalsForceBothRegular {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X) (c : Real) (hc : 0 < c)
    (hmass : ∀ t : NNReal, 0 < t →
      c ≤ P.real {w | 0 < X t w} ∧ c ≤ P.real {w | X t w < 0}) :
    IsRegularFor P X 0 (Ioi 0) ∧ IsRegularFor P X 0 (Iio 0) := by
  sorry
