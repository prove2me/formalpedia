-- Prove2me | Theorems.hex_7b.hex_ac.Thm_Kyprianou_Ch05_subordinatorTailIntegrabilityV1
-- name    : Kyprianou.Ch05.subordinatorTailIntegrabilityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T11:34:36.678814+00:00
-- url     : https://prove2.me/theorems/7bac931c-8a50-50e1-80c0-b2b79935e79b
-- title:
--   Finite-mean subordinator Levy tail is integrable and finite almost everywhere
-- statement:
--   Finite-mean subordinator Levy tail is integrable and finite almost everywhere
-- source:
--   Kyprianou (2006), Theorem 5.7; finite-mean tail estimates.

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.subordinatorTailIntegrabilityV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hFiniteMean : Integrable (Y (1 : NNReal)) P) :
    IntegrableOn (fun y : Real => (Pi (Ioi y)).toReal) (Ici 0) volume ∧
      ∀ᵐ y ∂volume.restrict (Ici (0 : Real)), Pi (Ioi y) < ⊤ := by sorry
