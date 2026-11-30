-- Prove2me | Theorems.hex_67.hex_44.Thm_Kyprianou_Ch05_creepingWeightedMassBalanceV1
-- name    : Kyprianou.Ch05.creepingWeightedMassBalanceV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:03:35.783207+00:00
-- url     : https://prove2.me/theorems/6744aa32-0a4c-5696-898a-a6195e4ec43d
-- title:
--   creepingWeightedMassBalanceV1
-- statement:
--   Multiply pointwise mass conservation by the positive Laplace weight and integrate, using measurable creeping and cumulative killing terms.
-- source:
--   Kyprianou (2006), Chapter 5, Theorem 5.9

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology

theorem Kyprianou.Ch05.creepingWeightedMassBalanceV1
    (U : Measure ℝ) (c j : ℝ → ENNReal) (eta θ : ℝ)
    (hc : Measurable c) (hθ : 0 < θ)
    (h : ∀ x : ℝ, 0 < x → c x + j x + ENNReal.ofReal eta * U (Iic x) = 1) :
    (∫⁻ x in Ioi (0 : ℝ), c x * ENNReal.ofReal (Real.exp (-θ*x))) +
      ((∫⁻ x in Ioi (0 : ℝ), j x * ENNReal.ofReal (Real.exp (-θ*x))) +
       (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal eta * U (Iic x) *
         ENNReal.ofReal (Real.exp (-θ*x)))) =
      ENNReal.ofReal (1/θ) := by sorry
