-- Prove2me | Theorems.hex_6e.hex_41.Thm_Kyprianou_Ch05_weightedPositivePushforwardTruncatedV1
-- name    : Kyprianou.Ch05.weightedPositivePushforwardTruncatedV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:47:46.6673+00:00
-- url     : https://prove2.me/theorems/6e41f994-5505-4d08-8e08-add024231922
-- title:
--   weightedPositivePushforwardTruncatedV1
-- statement:
--   A nonnegative weighted truncated moment transfers through the mark pushforward.
-- source:
--   Kyprianou (2006), Exercise 5.4, projected Levy measure

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Complex Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.weightedPositivePushforwardTruncatedV1
    {E : Type} [MeasurableSpace E] (Pi : Measure E)
    (q : E → ℝ) (hq : Measurable q)
    (hi : Integrable (fun z => min (1 : ℝ) |q z|) Pi) :
    Integrable (fun z : ℝ => min (1 : ℝ) |z|) ((Pi.map q).restrict (Ioi 0)) := by sorry
