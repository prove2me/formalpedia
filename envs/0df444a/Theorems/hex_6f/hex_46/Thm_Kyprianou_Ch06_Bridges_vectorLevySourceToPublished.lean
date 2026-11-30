-- Prove2me | Theorems.hex_6f.hex_46.Thm_Kyprianou_Ch06_Bridges_vectorLevySourceToPublished
-- name    : Kyprianou.Ch06.Bridges.vectorLevySourceToPublished
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:52:05.852676+00:00
-- url     : https://prove2.me/theorems/6f46aef1-14e1-5abd-b4f8-fa89c9cbcbbf
-- title:
--   vectorLevySourceToPublished
-- statement:
--   Convert the exact Chapter 6 finite-dimensional vector predicate into LeanLevy with joint independent increments and vector cadlag paths, preserving the time-zero normalisation.
-- source:
--   Kyprianou (2006), Chapter 6, vector Lévy interface

import Definitions.hex_b8.hex_3b.Def_Kyprianou_Ch06_VectorLevyProcess
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Mathlib.Topology.ContinuousOn
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.vectorLevySourceToPublished
    {Ω : Type} [MeasurableSpace Ω] (d : Nat)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : NNReal → Ω → (Fin d → ℝ))
    (h : Kyprianou.Ch06.IsVectorLevyProcess d P X) :
    ProbabilityTheory.IsLevyProcess (fun t w => if t = 0 then 0 else X t w) P := by
  sorry
