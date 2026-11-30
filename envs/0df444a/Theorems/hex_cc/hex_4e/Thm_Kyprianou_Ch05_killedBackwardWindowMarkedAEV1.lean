-- Prove2me | Theorems.hex_cc.hex_4e.Thm_Kyprianou_Ch05_killedBackwardWindowMarkedAEV1
-- name    : Kyprianou.Ch05.killedBackwardWindowMarkedAEV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:10:37.283331+00:00
-- url     : https://prove2.me/theorems/cc4e4518-0e75-410e-a056-b754252bf61a
-- title:
--   killedBackwardWindowMarkedAEV1
-- statement:
--   On the conull strictly increasing cadlag paths, visits to a half-open spatial window are equivalent to a finite killed passage at the lower endpoint with post-value below the upper endpoint.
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

theorem Kyprianou.Ch05.killedBackwardWindowMarkedAEV1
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
    (hInfinite : Pi (Set.Ioi (0 : Real)) = ⊤)
    (r x : ℝ) (hr : 0 < r) :
    {w | ∃ s : NNReal, (s : WithTop NNReal) < death w ∧ r ≤ Y s w ∧ Y s w < x} =ᵐ[P]
      {w | PassageFinite Y death r w ∧ Y (passageFiniteTime Y death r w) w < x} := by sorry
