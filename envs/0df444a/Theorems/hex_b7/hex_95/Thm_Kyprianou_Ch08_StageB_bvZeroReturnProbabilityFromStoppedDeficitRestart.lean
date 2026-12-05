-- Prove2me | Theorems.hex_b7.hex_95.Thm_Kyprianou_Ch08_StageB_bvZeroReturnProbabilityFromStoppedDeficitRestart
-- name    : Kyprianou.Ch08.StageB.bvZeroReturnProbabilityFromStoppedDeficitRestart
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:57:04.114527+00:00
-- url     : https://prove2.me/theorems/b7958a31-4ab1-5256-95f2-f2f721f074e1
-- title:
--   Return probability from the actual stopped deficit and future process
-- statement:
--   Given the actual post-ruin crossing description of the return event and the strict upcrossing law, its probability equals the exponentially weighted actual ruin deficit payoff.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_32.hex_ae.Thm_Kyprianou_Ch04_exercise49StoppedDeficitFutureProductV1
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem Kyprianou.Ch08.StageB.bvZeroReturnProbabilityFromStoppedDeficitRestart {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)
    (hX : IsLevyProcess X P)
    (hJoint : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2))
    (hCadlag : ∀ w, IsCadlag (fun t => X t w))
    (hRight : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (c : ℝ)
    (hPass : ∀ a : ℝ, 0 < a →
      P {w | ∃ t : ℝ≥0, 0 < t ∧ a < X t w} = ENNReal.ofReal (Real.exp (-c * a))) :
    let τ : Ω → WithTop ℝ≥0 := fun w => sInf
      {u | ∃ t : ℝ≥0, u = (t : WithTop ℝ≥0) ∧ 0 < t ∧ X t w < 0}
    let r : Ω → ℝ≥0 := fun w => (τ w).untopD 0
    Measurable τ →
    (∀ᵐ w ∂(P.restrict {w | τ w ≠ ⊤}), X (r w) w < 0) →
    (∀ᵐ w ∂P, (∃ t : ℝ≥0, 0 < t ∧ X t w = 0) ↔
      (τ w ≠ ⊤ ∧ ∃ u : ℝ≥0, 0 < u ∧ 0 < X (r w + u) w)) →
    P {w | ∃ t : ℝ≥0, 0 < t ∧ X t w = 0} =
      ∫⁻ w in {w | τ w ≠ ⊤}, ENNReal.ofReal (Real.exp (c * X (r w) w)) ∂P := by sorry
