-- Prove2me | Theorems.hex_bc.hex_d0.Thm_Kyprianou_Ch06_Bridges_normalisationPathLaw
-- name    : Kyprianou.Ch06.Bridges.normalisationPathLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:43:30.24724+00:00
-- url     : https://prove2.me/theorems/bcd0c719-8169-5e80-82a9-f7c8105eb4ec
-- title:
--   normalisationPathLaw
-- statement:
--   The time-zero modification preserves the law of the whole coordinate path by simultaneous almost-sure equality.
-- source:
--   Kyprianou (2006), Chapter 6, cross-chapter interface

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_a5.hex_44.Thm_Kyprianou_Ch06_realLevyComponentsToPublished
import Theorems.hex_06.hex_f9.Thm_Kyprianou_Ch06_zeroTimeNormalisationAeEq
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.normalisationPathLaw
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (X : NNReal → Ω → ℝ)
    (h : Kyprianou.Ch06.IsRealLevyProcess P X) :
    Measure.map (fun w => fun t : NNReal => if t = 0 then 0 else X t w) P =
      Measure.map (fun w => fun t : NNReal => X t w) P := by
  sorry
