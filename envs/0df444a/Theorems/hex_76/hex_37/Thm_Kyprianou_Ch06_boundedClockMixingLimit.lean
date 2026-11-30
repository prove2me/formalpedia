-- Prove2me | Theorems.hex_76.hex_37.Thm_Kyprianou_Ch06_boundedClockMixingLimit
-- name    : Kyprianou.Ch06.boundedClockMixingLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T23:47:43.219406+00:00
-- url     : https://prove2.me/theorems/7637ff6c-e6a6-5656-9df5-73d6fb0028c3
-- title:
--   Dominated limit of bounded clock mixing
-- statement:
--   Use the common almost-sure right-continuity event and dominated convergence twice to pass the countable clock mixing identity to its continuous-time limit.
-- source:
--   Kyprianou (2006), Lemma 6.17

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Analysis.Complex.Exponential
open MeasureTheory Filter
open scoped NNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem boundedClockMixingLimit {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (e : Omega → NNReal) (he : Measurable e)
    (Y : NNReal → Omega → Complex)
    (hY : ∀ t, Measurable (Y t))
    (hBound : ∀ t w, ‖Y t w‖ ≤ 1)
    (hRC : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt
      (fun s => Y s w) (Set.Ici t) t)
    (idx : Nat → NNReal → Nat) (grid : Nat → Nat → NNReal)
    (hi : ∀ k, Measurable (idx k))
    (hgrid : ∀ t, Tendsto (fun k => grid k (idx k t)) atTop (𝓝[Set.Ici t] t))
    (hMix : ∀ k, (∫ w, Y (grid k (idx k (e w))) w ∂P) =
      ∫ w, (∫ v, Y (grid k (idx k (e w))) v ∂P) ∂P) :
    (∫ w, Y (e w) w ∂P) = ∫ w, (∫ v, Y (e w) v ∂P) ∂P := by
  sorry
end Kyprianou.Ch06
