-- Prove2me | Theorems.hex_5e.hex_82.Thm_symmetricStableCannotCreepInEitherDirectionV1
-- name    : symmetricStableCannotCreepInEitherDirectionV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:21:06.758562+00:00
-- url     : https://prove2.me/theorems/5e8203a8-6596-5ad3-9a75-e38270b31c3d
-- title:
--   Symmetric stable Lévy processes with index below two cannot creep in either direction
-- statement:
--   An even stable characteristic exponent gives the same full path law after reflection, hence the same upward and downward creeping probabilities. The characteristic exponent grows more slowly than the quadratic Gaussian term. The Gaussian criterion then shows that neither probability is positive.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.6(v), no-creeping part.

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Theorems.hex_59.hex_e0.Thm_Kyprianou_Ch06_Bridges_realSourceWholePathLawEq
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_c6.hex_d0.Thm_Kyprianou_Ch07_exercise7_6_GaussianAndTwoSidedCreeping
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.Tactic
import Theorems.hex_e1.hex_10.Thm_Kyprianou_Ch04_exercise49RationalClockEqV3
import Theorems.hex_39.hex_25.Thm_Kyprianou_Ch04_exercise49RationalClockMeasurableV3
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open ProbabilityTheory MeasureTheory Filter Set Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem symmetricStableCannotCreepInEitherDirectionV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (b : ℝ) (sigma2 : NNReal) (Pi : Measure ℝ) (Ψ : ℝ → ℂ)
    (hX : IsRealLevyProcess P X) (hTriplet : IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hΨ : ∀ (t : NNReal) (θ : ℝ),
      (∫ w, Complex.exp (Complex.I * (↑(θ * X t w) : ℂ)) ∂P) =
      Complex.exp (-((t:ℝ):ℂ) * Ψ θ))
    (α c : ℝ) (hα : α < 2) (hStable : ∀ θ : ℝ, Ψ θ = ((c * |θ| ^ α : ℝ) : ℂ)) :
    ¬ (0 < creepingProbability P X (fun _ => ⊤) 1) ∧
    ¬ (0 < creepingProbability P (fun t w => -X t w) (fun _ => ⊤) 1) := by sorry
