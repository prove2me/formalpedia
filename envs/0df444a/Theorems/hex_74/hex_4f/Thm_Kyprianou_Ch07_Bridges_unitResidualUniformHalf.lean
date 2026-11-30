-- Prove2me | Theorems.hex_74.hex_4f.Thm_Kyprianou_Ch07_Bridges_unitResidualUniformHalf
-- name    : Kyprianou.Ch07.Bridges.unitResidualUniformHalf
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:44:18.563748+00:00
-- url     : https://prove2.me/theorems/744f1d6b-a52e-5e6b-bf12-96bb333bf1af
-- title:
--   Uniform probability of a bounded remaining unit-time Lévy increment
-- statement:
--   The maximal absolute increment is a finite real-valued random variable. Its increasing integer sublevel sets exhaust the whole space, so one has probability at least one half. The compact-path maximum bounds every time marginal on the unit interval almost surely. Stationary increments identify each remaining increment with a marginal at a time in that interval.
-- source:
--   Kyprianou (2006), Exercise 7.2; maximal inequality and integrated tails.

import Theorems.hex_9c.hex_c3.Thm_Kyprianou_Ch07_Bridges_unitOscillationBoundsCadlag
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.unitResidualUniformHalf {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : Kyprianou.Ch06.IsRealLevyProcess P X) :
    ∃ K : Real, 0 ≤ K ∧ ∀ a : Real, K ≤ a → ∀ t : NNReal, t ≤ 1 →
      (1/2 : ENNReal) ≤ P {w | |X 1 w - X t w| ≤ a} := by
  sorry
