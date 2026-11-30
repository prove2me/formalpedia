-- Prove2me | Theorems.hex_9d.hex_41.Thm_Kyprianou_Ch05_exercise52NonnegativeLaplaceMarginalEqV1
-- name    : Kyprianou.Ch05.exercise52NonnegativeLaplaceMarginalEqV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-26T18:41:44.453964+00:00
-- url     : https://prove2.me/theorems/9d41b99e-aa00-54bf-ab53-cf6408db86b7
-- title:
--   Nonnegative random variables with matching real Laplace moments have identical pushforward laws
-- statement:
--   Nonnegative random variables with matching real Laplace moments have identical pushforward laws
-- source:
--   Kyprianou (2006), Exercise 5.2(ii)

import Mathlib
import Definitions.hex_6a.hex_1c.Def_LeanLevy_Processes_CompoundPoisson
import Definitions.hex_c0.hex_c9.Def_Kyprianou_Ch05_RenewalEpochProcess
import Definitions.hex_b8.hex_7a.Def_levy_foundations_isCompoundPoissonDriver
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_42.hex_f5.Def_Kyprianou_Ch05_RiskConditionalPassage
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Set
open Kyprianou.Ch05

theorem Kyprianou.Ch05.exercise52NonnegativeLaplaceMarginalEqV1
    {Omega Lambda : Type} [MeasurableSpace Omega] [MeasurableSpace Lambda]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Q : Measure Lambda) [IsProbabilityMeasure Q]
    (A : Omega → ℝ) (B : Lambda → ℝ)
    (ha : AEMeasurable A P) (hb : AEMeasurable B Q)
    (hpa : ∀ᵐ w ∂P, 0 ≤ A w) (hpb : ∀ᵐ w ∂Q, 0 ≤ B w)
    (hEq : ∀ theta : ℝ, 0 < theta →
      (∫ w, Real.exp (-theta*A w) ∂P) = (∫ w, Real.exp (-theta*B w) ∂Q)) :
    P.map A = Q.map B := by
  sorry
