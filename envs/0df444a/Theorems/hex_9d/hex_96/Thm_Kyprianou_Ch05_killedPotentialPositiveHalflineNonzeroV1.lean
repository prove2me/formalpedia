-- Prove2me | Theorems.hex_9d.hex_96.Thm_Kyprianou_Ch05_killedPotentialPositiveHalflineNonzeroV1
-- name    : Kyprianou.Ch05.killedPotentialPositiveHalflineNonzeroV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:34:26.751819+00:00
-- url     : https://prove2.me/theorems/9d96ddc6-2325-4e7a-b839-4b173b4aead6
-- title:
--   killedPotentialPositiveHalflineNonzeroV1
-- statement:
--   Strict increase gives a positive stopped value at each positive time. On the time interval [1,2] the surviving mass is bounded below by survival at two, so the positive-halfline potential is nonzero.
-- source:
--   Kyprianou (2006), Chapter 5, Theorem 5.9

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.killedPotentialPositiveHalflineNonzeroV1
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
    (U : ℝ → Measure ℝ) (hPotential : IsKilledPotentialFamily P Y death U) :
    (U 0).restrict (Ioi 0) ≠ 0 := by sorry
