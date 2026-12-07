-- Prove2me | Theorems.hex_93.hex_6b.Thm_Kyprianou_Ch10_ProgenyClock_bounded_to_infinite_jump_has_zero_probability
-- name    : Kyprianou.Ch10.ProgenyClock.bounded_to_infinite_jump_has_zero_probability
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:21:57.669682+00:00
-- url     : https://prove2.me/theorems/936b9a61-fcf6-56b9-a19f-ca6f76f12e5d
-- title:
--   A sublinear short-step bound excludes abrupt explosion from bounded mass
-- statement:
--   A bounded-to-infinite jump is seen in some grid cell. Sum the single-cell bounds and let the number of grid cells increase, then exhaust all horizons.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
open Kyprianou.Ch10

theorem Kyprianou.Ch10.ProgenyClock.bounded_to_infinite_jump_has_zero_probability {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (x a : Time)
    (c : ℝ → ℝ)
    (hRate : Tendsto (fun h => c h / h) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hStep : ∀ (s h : Time),
        Y.law x ({w | Y.process s w ≤ (a : Mass)} ∩
          {w | Y.process (s+h) w = ⊤}) ≤ ENNReal.ofReal ((a : ℝ) * c h)) :
    Y.law x {w | ∃ τ : Time, 0 < τ ∧
      (∀ s < τ, Y.process s w ≤ (a : Mass)) ∧
      (∀ s ≥ τ, Y.process s w = ⊤)} = 0 := by
  sorry
