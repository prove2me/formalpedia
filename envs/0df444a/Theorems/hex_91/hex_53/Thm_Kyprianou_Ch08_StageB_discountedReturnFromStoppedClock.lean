-- Prove2me | Theorems.hex_91.hex_53.Thm_Kyprianou_Ch08_StageB_discountedReturnFromStoppedClock
-- name    : Kyprianou.Ch08.StageB.discountedReturnFromStoppedClock
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:30:33.201471+00:00
-- url     : https://prove2.me/theorems/91537ec0-9308-541e-a3c6-c9ad17c827ad
-- title:
--   Discounted actual point return from stopped time and deficit
-- statement:
--   When the actual point-return clock equals the finite strict ruin time plus the strict upper passage of the future increments from the ruin deficit, its discounted expectation is the exponential ruin-deficit payoff.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_46.hex_86.Thm_Kyprianou_Ch08_StageB_rawStrictUpcrossingClock
import Theorems.hex_1a.hex_16.Thm_Kyprianou_Ch08_StageB_discountedRestartProductReward
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.discountedReturnFromStoppedClock {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)
    (hJoint : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2))
    (hRight : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (p c : ℝ) (τ T : Ω → WithTop ℝ≥0) (hτ : Measurable τ) :
    let E : Set Ω := {w | τ w ≠ ⊤}
    let r : Ω → ℝ≥0 := fun w => (τ w).untopD 0
    let Z : Ω → ℝ := fun w => -X (r w) w
    let Y : Ω → (ℝ≥0 → ℝ) := fun w t => X (r w+t) w - X (r w) w
    (∀ᵐ w ∂(P.restrict E), 0 ≤ Z w) →
    (Measure.map (fun w => ((r w,Z w),Y w)) (P.restrict E) =
      ((P.restrict E).map (fun w => (r w,Z w))).prod (P.map (fun w t => X t w))) →
    (∀ᵐ w ∂P, τ w = ⊤ → T w = ⊤) →
    (∀ᵐ w ∂P, τ w ≠ ⊤ →
      T w = (r w : WithTop ℝ≥0) + tauPlus (fun t (_ : Unit) => Y w t) (Z w) ()) →
    (∀ z : ℝ, 0 ≤ z →
      (∫⁻ w, ENNReal.ofReal (discountedAt p (tauPlus X z w)) ∂P) =
        ENNReal.ofReal (Real.exp (-c*z))) →
    (∫⁻ w, ENNReal.ofReal (discountedAt p (T w)) ∂P) =
      ∫⁻ w in E, ENNReal.ofReal (Real.exp (-p * (r w : ℝ) + c * X (r w) w)) ∂P := by sorry
