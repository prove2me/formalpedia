-- Prove2me | Theorems.hex_c7.hex_bf.Thm_Kyprianou_Ch05_creepingLeftUpperSemicontinuousV1
-- name    : Kyprianou.Ch05.creepingLeftUpperSemicontinuousV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:14:11.371493+00:00
-- url     : https://prove2.me/theorems/c7bfe704-0341-41ca-bd83-c3b249a2f44b
-- title:
--   creepingLeftUpperSemicontinuousV1
-- statement:
--   Backward spatial-window visits decrease to creeping at the upper endpoint by quasi-left-continuity and the no-jump-landing property.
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

theorem Kyprianou.Ch05.creepingLeftUpperSemicontinuousV1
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
    ∀ s : ℝ, 0 < s → ∀ c : ℝ, p s < c →
      ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioo (s-δ) s, p t < c := by sorry
