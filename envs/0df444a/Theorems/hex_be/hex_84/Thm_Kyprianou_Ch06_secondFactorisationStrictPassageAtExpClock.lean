-- Prove2me | Theorems.hex_be.hex_84.Thm_Kyprianou_Ch06_secondFactorisationStrictPassageAtExpClock
-- name    : Kyprianou.Ch06.secondFactorisationStrictPassageAtExpClock
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T22:34:25.859151+00:00
-- url     : https://prove2.me/theorems/be84416e-ae4e-58a9-a4b7-5d927e675a4b
-- title:
--   Measurable exponential-clock strict-passage factorisation
-- statement:
--   Measurable exponential-clock strict-passage factorisation
-- source:
--   Kyprianou (2006), Exercise 6.7, printed p. 176, parts (i) and (ii).; exact component of Kyprianou.Ch06.secondWienerHopfFactorisationIdentityV3

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06

theorem secondFactorisationStrictPassageAtExpClock
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (expTime : Real → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hExpTimeMeas : ∀ alpha : Real, 0 < alpha → Measurable (expTime alpha))
    (hExpTime : ∀ (alpha : Real), 0 < alpha →
      ∀ t : NNReal,
        P {omega | t < expTime alpha omega} =
          ENNReal.ofReal (Real.exp (-alpha * (t : Real))))
    (hExpIndependent : ∀ alpha : Real, 0 < alpha →
      ∀ (m : Nat) (times : Fin m → NNReal)
        (A : Fin m → Set Real) (B : Set NNReal),
        (∀ i, MeasurableSet (A i)) → MeasurableSet B →
        P {omega | expTime alpha omega ∈ B ∧
          (∀ i : Fin m, X (times i) omega ∈ A i)} =
            P {omega | expTime alpha omega ∈ B} *
            P {omega |
              ∀ i : Fin m, X (times i) omega ∈ A i}) :
    (∀ (alpha beta x : Real), 0 < alpha → 0 ≤ beta →
      AEMeasurable (fun omega => runningMaximum X (expTime alpha omega) omega) P ∧
      AEMeasurable (firstEntranceTime X 0 (Set.Ioi x)) P ∧
      0 < (∫ omega, Real.exp (-beta *
        runningMaximum X (expTime alpha omega) omega) ∂P)) ∧
    (∀ (alpha beta x : Real), 0 < alpha → 0 ≤ beta →
      (∫ omega,
        let tau := firstEntranceTime X 0 (Set.Ioi x) omega
        if tau = ⊤ then (0 : Real)
        else Real.exp (-alpha * (↑(tau.untopD 0) : Real) -
          beta * X (tau.untopD 0) omega) ∂P) =
      (∫ omega,
        if x < runningMaximum X (expTime alpha omega) omega
        then Real.exp (-beta *
          runningMaximum X (expTime alpha omega) omega)
        else (0 : Real) ∂P) /
      (∫ omega,
        Real.exp (-beta *
          runningMaximum X (expTime alpha omega) omega) ∂P)) := by
  sorry

end Kyprianou.Ch06
