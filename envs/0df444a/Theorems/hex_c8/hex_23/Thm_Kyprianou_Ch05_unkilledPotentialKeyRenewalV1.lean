-- Prove2me | Theorems.hex_c8.hex_23.Thm_Kyprianou_Ch05_unkilledPotentialKeyRenewalV1
-- name    : Kyprianou.Ch05.unkilledPotentialKeyRenewalV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T22:38:59.691352+00:00
-- url     : https://prove2.me/theorems/c8235a96-8848-4d03-a2f1-37f30f8860f3
-- title:
--   Key renewal convergence for the unkilled potential
-- statement:
--   Specialize the key renewal theorem to the unkilled finite-mean nonlattice subordinator potential.
-- source:
--   Kyprianou (2006), Theorem 5.7

import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
open MeasureTheory Filter Set ProbabilityTheory Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.unkilledPotentialKeyRenewalV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0)
    (U : Real → Measure Real) (hPotential : IsKilledPotentialFamily P Y death U)
    (hFiniteMean : Integrable (Y 1) P)
    (hPositiveMean : 0 < ∫ w, Y 1 w ∂P)
    (hNonLattice : NonLatticeMeasure (U 0))
    (h : Real → Real) (hm : Measurable h) (hDRI : DirectlyRiemannIntegrable h) :
    Tendsto (fun x : Real => ∫ v in Icc 0 x, h (x-v) ∂(U 0)) atTop
      (nhds ((∫ t in Ici 0, h t ∂volume) / (∫ w, Y 1 w ∂P))) := by sorry
