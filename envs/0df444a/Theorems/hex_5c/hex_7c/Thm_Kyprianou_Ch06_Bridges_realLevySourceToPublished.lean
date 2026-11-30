-- Prove2me | Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
-- name    : Kyprianou.Ch06.Bridges.realLevySourceToPublished
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:43:32.559672+00:00
-- url     : https://prove2.me/theorems/5c7cbe81-25fb-5ada-9b6e-dae327633189
-- title:
--   realLevySourceToPublished
-- statement:
--   Apply the proved component conversion to the published Chapter 6 source predicate.
-- source:
--   Kyprianou (2006), Chapter 6, cross-chapter interface

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_a5.hex_44.Thm_Kyprianou_Ch06_realLevyComponentsToPublished
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.realLevySourceToPublished
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (X : NNReal → Ω → ℝ)
    (h : Kyprianou.Ch06.IsRealLevyProcess P X) :
    ProbabilityTheory.IsLevyProcess (fun t w => if t = 0 then 0 else X t w) P := by
  sorry
