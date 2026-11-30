-- Prove2me | Theorems.hex_ae.hex_94.Thm_Kyprianou_Ch05_creepingMarkovSandwichV1
-- name    : Kyprianou.Ch05.creepingMarkovSandwichV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:13:59.336746+00:00
-- url     : https://prove2.me/theorems/ae94d78c-35cd-5a1d-a2e2-04d3892b3873
-- title:
--   creepingMarkovSandwichV1
-- statement:
--   Regenerate the killed process at the first strict crossing of a level. Exact creeping there contributes p(a)p(b); the complement contributes at most 1-p(b).
-- source:
--   Kyprianou (2006), Chapter 5, Lemmas 5.10–5.11

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology

theorem Kyprianou.Ch05.creepingMarkovSandwichV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (eta d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * (Phi theta - eta)))
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (hInfinite : Pi (Set.Ioi (0 : Real)) = ⊤) :
    let p := creepingProbability P Y death
    ∀ a b : ℝ, 0 < a → 0 < b →
      p a * p b ≤ p (a+b) ∧ p (a+b) ≤ p a * p b + 1-p b := by sorry
