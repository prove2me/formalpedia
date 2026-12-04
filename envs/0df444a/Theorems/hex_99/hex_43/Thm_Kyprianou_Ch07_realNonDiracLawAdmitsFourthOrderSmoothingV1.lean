-- Prove2me | Theorems.hex_99.hex_43.Thm_Kyprianou_Ch07_realNonDiracLawAdmitsFourthOrderSmoothingV1
-- name    : Kyprianou.Ch07.realNonDiracLawAdmitsFourthOrderSmoothingV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:28:50.278679+00:00
-- url     : https://prove2.me/theorems/9943a3b5-26e8-59c4-9e30-e071eb92de6d
-- title:
--   Kyprianou.Ch07.realNonDiracLawAdmitsFourthOrderSmoothingV1
-- statement:
--   Automatically extracted helper theorem Kyprianou.Ch07.realNonDiracLawAdmitsFourthOrderSmoothingV1 from oversized parent candidate 6f3ff2ddef55ad2639207a540213cd99a7cc04dd9b1bb59a8d5f1f23367483b3.
-- source:
--   candidate-decomposition:d0afbb73-651c-58f8-a405-3d8153c03ad4:6f3ff2ddef55ad2639207a540213cd99a7cc04dd9b1bb59a8d5f1f23367483b3

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.realNonDiracLawAdmitsFourthOrderSmoothingV1
    (M : Measure ℝ) [IsProbabilityMeasure M] (hM : ∀ x : ℝ, M ≠ Measure.dirac x) :
    ∃ N : Measure ℝ, IsProbabilityMeasure N ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ θ : ℝ, |θ| ≤ 1 → ‖charFun M θ-charFun N θ‖ ≤ C*θ^4)
      ∧ ∀ η : ℝ, 0 < η → ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ θ : ℝ, η ≤ |θ| → ‖charFun N θ‖ ≤ q := by sorry
