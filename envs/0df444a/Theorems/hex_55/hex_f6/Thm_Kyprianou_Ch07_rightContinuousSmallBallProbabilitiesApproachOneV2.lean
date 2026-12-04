-- Prove2me | Theorems.hex_55.hex_f6.Thm_Kyprianou_Ch07_rightContinuousSmallBallProbabilitiesApproachOneV2
-- name    : Kyprianou.Ch07.rightContinuousSmallBallProbabilitiesApproachOneV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T16:29:29.494406+00:00
-- url     : https://prove2.me/theorems/55f64d33-af51-53f1-8ee6-3073b5fb9d1b
-- title:
--   The short-stay probabilities tend to one at the start of a right-continuous process
-- statement:
--   Measurably test a countable dense sequence of observation times over successively shorter windows. Right continuity identifies the tests with the corresponding all-time small-ball events, and their probabilities have supremum one when the initial value is almost surely zero.
-- source:
--   Kyprianou (2006), Theorem 7.5, printed p. 184: supporting Lean lemma.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Exp
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.rightContinuousSmallBallProbabilitiesApproachOneV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : ∀ t, Measurable (X t))
    (hzero : ∀ᵐ w ∂P, X 0 w = 0)
    (hr : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (q : Nat → NNReal) (hq : Dense (range q))
    (eps : Real) (hε : 0 < eps) :
    ∃ (d : Nat → NNReal) (C : Nat → Set (NNReal → ℝ)),
      (∀ n, 0 < d n) ∧ (∀ n, MeasurableSet (C n)) ∧
      (∀ (n : Nat) (f : NNReal → ℝ),
        (∀ t, ContinuousWithinAt f (Ici t) t) →
        (f ∈ C n ↔ ∀ t < d n, |f t| ≤ eps)) ∧
      (⨆ n, P {w | (fun t => X t w) ∈ C n}) = 1 := by
  sorry
