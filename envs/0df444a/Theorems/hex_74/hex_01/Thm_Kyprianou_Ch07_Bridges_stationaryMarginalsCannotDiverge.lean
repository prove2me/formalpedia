-- Prove2me | Theorems.hex_74.hex_01.Thm_Kyprianou_Ch07_Bridges_stationaryMarginalsCannotDiverge
-- name    : Kyprianou.Ch07.Bridges.stationaryMarginalsCannotDiverge
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:33:12.237135+00:00
-- url     : https://prove2.me/theorems/74012b25-0335-5c90-bee0-a6760d299730
-- title:
--   Real stationary marginals cannot diverge almost surely to positive infinity
-- statement:
--   A finite real random variable lies below some integer with positive probability. Stationarity keeps that probability fixed at every index. If the sequence tended to positive infinity almost surely, the events of remaining above the integer from a given index onward would increase to probability one, contradicting the fixed positive probability of being below the integer at that index.
-- source:
--   Kyprianou (2006), Theorem 7.2(iii); stationary future supremum argument.

import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Order.Filter.IsBounded
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.stationaryMarginalsCannotDiverge {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (M : Nat → Omega → Real) (hm : ∀ n, Measurable (M n))
    (hl : ∀ n, P.map (M n)=P.map (M 0)) :
    ¬ (∀ᵐ w ∂P, Tendsto (fun n : Nat => M n w) atTop atTop) := by
  sorry
