-- Prove2me | Theorems.hex_9a.hex_42.Thm_Kyprianou_Ch10_Bridges_originalTotalProgenyAtZeroCounterexample
-- name    : Kyprianou.Ch10.Bridges.originalTotalProgenyAtZeroCounterexample
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:38:49.475812+00:00
-- url     : https://prove2.me/theorems/9a4261b0-85bf-5e0b-9e39-dd2845c28ae0
-- title:
--   The original finite-stop total-progeny definition includes negative time
-- statement:
--   An atomless inserted zero preserves the linear branching marginals and forces extinction. The finite-stop integral includes every negative real time, where the nonnegative-time coercion reads the positive initial mass; the integral is infinite while the mechanism has rightmost root zero.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows extinction discountedUntil progenyUntil extendedProgenyLaplace)

theorem Kyprianou.Ch10.Bridges.originalTotalProgenyAtZeroCounterexample : ¬ Kyprianou.Ch10.StageD1Certificates.certCorollary10_9 := by sorry
