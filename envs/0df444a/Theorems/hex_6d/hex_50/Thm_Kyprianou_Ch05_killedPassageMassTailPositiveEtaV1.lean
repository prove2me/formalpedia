-- Prove2me | Theorems.hex_6d.hex_50.Thm_Kyprianou_Ch05_killedPassageMassTailPositiveEtaV1
-- name    : Kyprianou.Ch05.killedPassageMassTailPositiveEtaV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:49:24.719824+00:00
-- url     : https://prove2.me/theorems/6d50acbe-b917-508f-9276-7e53b19ea804
-- title:
--   killedPassageMassTailPositiveEtaV1
-- statement:
--   The existing path-clock formulas identify finite-passage mass with the positive killing rate times the potential tail.
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.killedPassageMassTailPositiveEtaV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta d : ℝ) (Pi : Measure ℝ) (Phi : ℝ → ℝ)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : ℝ), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : ℝ) * (Phi theta - eta)))
    (hInfinite : Pi (Ioi (0 : ℝ)) = ⊤)
    (U : ℝ → Measure ℝ) (hPotential : IsKilledPotentialFamily P Y death U)
    (heta : 0 < eta) (x : ℝ) (hx : 0 ≤ x) :
    P {w | PassageFinite Y death x w} = ENNReal.ofReal eta * U 0 (Ioi x) := by sorry
