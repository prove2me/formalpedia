-- Prove2me | Theorems.hex_60.hex_d2.Thm_realLevyProcessPullsBackAlongMeasurePreservingV1
-- name    : realLevyProcessPullsBackAlongMeasurePreservingV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:10:20.769953+00:00
-- url     : https://prove2.me/theorems/60d2cc1f-7923-5219-baa6-cc84e01a05c6
-- title:
--   Real Lévy processes pull back along a measure-preserving map
-- statement:
--   A measure-preserving change of sample space preserves measurability, the starting value, stationary independent increments and the almost-sure path conditions of a real Lévy process.
-- source:
--   Kyprianou (2006), Chapter 7

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.MeasureSpace
open MeasureTheory Set ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem realLevyProcessPullsBackAlongMeasurePreservingV1
    {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) (Q : Measure E)
    (pi : E → Omega) (hpi : MeasurePreserving pi Q P)
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X) :
    IsRealLevyProcess Q (fun t z => X t (pi z)) := by sorry
