-- Prove2me | Theorems.hex_9f.hex_ef.Thm_Kyprianou_Ch09_McKean_actualHorizonPushforward
-- name    : Kyprianou.Ch09.McKean.actualHorizonPushforward
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:59:05.788689+00:00
-- url     : https://prove2.me/theorems/9fef3be5-7f53-5d67-b3f3-11128ac05454
-- title:
--   Genuine law of the source's a.e. measurable exponential horizon
-- statement:
--   The source exponential horizon, when a.e. measurable, pushes its sampling measure forward to a probability on extended times satisfying the true exponential survival law at every finite time. At zero rate the horizon is a.s. infinite.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- After the added a.e.-measurability requirement, the source clock's
pushforward is a genuine probability measure with the required finite
survival law, including the q=0 case of a.s. infinite horizon. -/

theorem Kyprianou.Ch09.McKean.actualHorizonPushforward {E : Type} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (q : ℝ) (e : E → WithTop ℝ≥0)
    (he : AEMeasurable e ν) (hE : Kyprianou.Ch09.B1.ExponentialHorizon ν q e) :
    IsProbabilityMeasure (ν.map e) ∧
      ∀ s : ℝ≥0, (ν.map e) (Ioi (s : WithTop ℝ≥0)) =
        ENNReal.ofReal (Real.exp (-q * (s : ℝ))) := by sorry
