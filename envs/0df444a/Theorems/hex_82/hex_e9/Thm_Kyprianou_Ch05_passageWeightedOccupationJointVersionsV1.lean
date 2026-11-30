-- Prove2me | Theorems.hex_82.hex_e9.Thm_Kyprianou_Ch05_passageWeightedOccupationJointVersionsV1
-- name    : Kyprianou.Ch05.passageWeightedOccupationJointVersionsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T23:45:51.674486+00:00
-- url     : https://prove2.me/theorems/82e96bcf-dd0a-406a-bf6e-aa7c86592661
-- title:
--   Joint measurable versions of the two weighted occupation integrands
-- statement:
--   Use measurable versions of the entire time-state evaluation and the strict killed clock. The two weighted occupation integrands constructed from these versions are jointly measurable and nonnegative. Uniform path agreement yields simultaneous equality at all deterministic and elapsed times, including the random shifted time.
-- source:
--   Kyprianou (2006), Exercise 5.5, weighted occupation

import Mathlib
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem Kyprianou.Ch05.passageWeightedOccupationJointVersionsV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta : ℝ) (hKilled : IsKilledSubordinator P Y death eta)
    (alpha beta x : ℝ) (hx : 0 ≤ x) :
    ∃ F G : ℝ × Omega → ℝ, Measurable F ∧ Measurable G ∧
      (∀ p, 0 ≤ F p) ∧ (∀ p, 0 ≤ G p) ∧
      (∀ᵐ w ∂P, ∀ t : ℝ,
        F (t,w) = (if x < Y t.toNNReal w ∧
            (t.toNNReal : WithTop NNReal) < death w
          then Real.exp (-alpha*t-beta*Y t.toNNReal w) else 0) ∧
        G (t,w) = (if PassageFinite Y death x w ∧
            ((passageFiniteTime Y death x w + t.toNNReal : NNReal) : WithTop NNReal) < death w
          then Real.exp (-alpha * ((passageFiniteTime Y death x w + t.toNNReal : NNReal) : ℝ)
            - beta * Y (passageFiniteTime Y death x w + t.toNNReal) w) else 0)) := by sorry
