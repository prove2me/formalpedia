-- Prove2me | Theorems.hex_8b.hex_45.Thm_Kyprianou_Ch06_divergingCoordinateStationaryOffsetNullEvent
-- name    : Kyprianou.Ch06.divergingCoordinateStationaryOffsetNullEvent
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T18:59:19.675881+00:00
-- url     : https://prove2.me/theorems/8b45f43c-e4cc-5bc5-bb0c-a361a7b53305
-- title:
--   Divergence and a stationary offset exclude a persistent nonpositive sum
-- statement:
--   For real random variables with one coordinate diverging almost surely and the other having a common distribution, every event on which their sum is nonpositive almost surely at each integer index has probability zero. No independence of the coordinates is required.
-- source:
--   Kyprianou (2006), Exercise 6.5; positive-mean source eventually leaves its negative record set.

import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Probability.IdentDistrib
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem divergingCoordinateStationaryOffsetNullEvent {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (A B : ℕ → Omega → ℝ)
    (hA : ∀ n, Measurable (A n)) (hB : ∀ n, Measurable (B n))
    (hAtop : ∀ᵐ w ∂P, Tendsto (fun n => A n w) atTop atTop)
    (hLaw : ∀ n, IdentDistrib (B n) (B 0) P P)
    (E : Set Omega)
    (hE : ∀ n, ∀ᵐ w ∂P, w ∈ E → A n w + B n w ≤ 0) :
    P E = 0 := by
  sorry
end Kyprianou.Ch06
