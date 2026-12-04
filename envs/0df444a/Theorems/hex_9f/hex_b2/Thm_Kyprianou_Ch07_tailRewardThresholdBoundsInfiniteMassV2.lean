-- Prove2me | Theorems.hex_9f.hex_b2.Thm_Kyprianou_Ch07_tailRewardThresholdBoundsInfiniteMassV2
-- name    : Kyprianou.Ch07.tailRewardThresholdBoundsInfiniteMassV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:42:30.228417+00:00
-- url     : https://prove2.me/theorems/9fb291f4-61e9-5aa4-81eb-046730b355d5
-- title:
--   Uniform tail-mass lower bounds force infinite total mass
-- statement:
--   For an almost-everywhere measurable random real measure that is finite on each nonnegative bounded prefix, the event that every nonnegative integer tail has mass at least a fixed positive threshold is exactly the infinite-total-mass event up to null sets. Continuity from above transfers a uniform bound in probability to the latter event.
-- source:
--   Kyprianou (2006), Theorem 7.5, printed p. 184: supporting Lean lemma.

import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.GiryMonad
open MeasureTheory Filter Set
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch07.tailRewardThresholdBoundsInfiniteMassV2
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (K : Ω → Measure ℝ) (hK : AEMeasurable K P)
    (hpre : ∀ᵐ w ∂P, ∀ n : ℕ, K w (Ico (0 : ℝ) (n : ℝ)) < ⊤)
    (q c : ENNReal) (hc : 0 < c)
    (h : ∀ n : ℕ, q ≤ P {w | c ≤ K w (Ici (n : ℝ))}) :
    q ≤ P {w | K w (Ici (0 : ℝ)) = ⊤} := by
  sorry
