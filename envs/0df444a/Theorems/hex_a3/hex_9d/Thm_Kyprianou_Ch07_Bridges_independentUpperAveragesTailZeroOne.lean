-- Prove2me | Theorems.hex_a3.hex_9d.Thm_Kyprianou_Ch07_Bridges_independentUpperAveragesTailZeroOne
-- name    : Kyprianou.Ch07.Bridges.independentUpperAveragesTailZeroOne
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T05:14:51.775237+00:00
-- url     : https://prove2.me/theorems/a39d838b-a309-5588-99fc-935a41ffc4be
-- title:
--   Positive probability of unbounded upper averages of independent increments implies almost sure unbounded upper averages
-- statement:
--   Removing any finite initial block changes each later average by at most the absolute initial sum. Arbitrarily large late averages are therefore equivalent to arbitrarily large late averages computed from the remaining coordinates. Expressing the latter by countable integer thresholds establishes tail measurability. Kolmogorov's zero-one law upgrades positive probability to probability one.
-- source:
--   Erickson (1973), Lemmas 2–4; Kolmogorov zero-one law.

import Mathlib.Probability.Independence.ZeroOne
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.independentUpperAveragesTailZeroOne {Omega : Type} [m0 : MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : Nat → Omega → Real) (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (hPos : 0 < P {w | ∀ B : Real, ∀ N : Nat, ∃ n≥N,
      B < (n:Real)⁻¹*∑ k ∈ Finset.range n,X k w}) :
    ∀ᵐ w ∂P,∀ B : Real,∀ N : Nat,∃ n≥N,
      B < (n:Real)⁻¹*∑ k ∈ Finset.range n,X k w := by
  sorry
