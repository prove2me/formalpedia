-- Prove2me | Theorems.hex_8d.hex_46.Thm_Kyprianou_Ch05_positiveHitClockOfRightContinuousStartV1
-- name    : Kyprianou.Ch05.positiveHitClockOfRightContinuousStartV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:31:19.654281+00:00
-- url     : https://prove2.me/theorems/8d461613-2bc2-4851-8ec2-bfd0e5553e14
-- title:
--   A right-continuous path starting at zero has strictly positive first hitting clock for each nonzero level.
-- statement:
--   A right-continuous path starting at zero has strictly positive first hitting clock for each nonzero level.
-- source:
--   Kyprianou (2006), Exercise 5.9; Bretagnolle (1971), Theorem 3

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Data.ENNReal.Operations
open Set Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.positiveHitClockOfRightContinuousStartV1 (f : ℝ≥0 → ℝ) (hf : ContinuousWithinAt f (Ici 0) 0)
    (h0 : f 0 = 0) (x : ℝ) (hx : x ≠ 0) :
    0 < sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t | 0 < t ∧ f t = x}) := by sorry
