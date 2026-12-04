-- Prove2me | Theorems.hex_a3.hex_9b.Thm_rogozinTimePowersOfActualWienerHopfFactorsV1
-- name    : rogozinTimePowersOfActualWienerHopfFactorsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:48:06.313148+00:00
-- url     : https://prove2.me/theorems/a39bd979-7cad-550b-867f-a7148c41510b
-- title:
--   Actual Wiener–Hopf ladder-time powers under constant positivity
-- statement:
--   If the weak positive marginal probability of a non-compound-Poisson Lévy process is rho at every positive time, its actual ascending and descending ladder-time Laplace exponents at positive discount are positive constants times q^rho and q^(1−rho), respectively.
-- source:
--   Kyprianou Chapter 7, Exercises 7.4 and 7.7; Chapter 6, Theorem 6.16

import Definitions.hex_6a.hex_34.Def_SpherePacking
import Theorems.hex_78.hex_11.Thm_CohnElkies_integral_complexFrullaniKernel
import Mathlib
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_55.hex_ae.Def_Kyprianou_Ch06_AdmissibleWienerHopfFactor
import Theorems.hex_93.hex_c1.Thm_Kyprianou_Ch06_wienerHopfFactorisationAllFourPartsV2
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem rogozinTimePowersOfActualWienerHopfFactorsV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup Ldown : NNReal → Omega → NNReal)
    (e : Omega → NNReal) (p : Real)
    (psi : Real → Complex)
    (kappa kappaHat : Complex → Complex → Complex)
    (hp : 0 < p)
    (hX : IsRealLevyProcess P X)
    (hNonCompound : ¬ IsCompoundPoissonProcess P X)
    (hLup : IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hLdown :
      IsAdmissibleLocalTimeAtMaximum P F
        (fun t omega => -X t omega) Ldown)
    (hExpMeas : Measurable e)
    (hExp : ∀ t : NNReal,
      P {omega | t < e omega} =
        ENNReal.ofReal (Real.exp (-p * (t : Real))))
    (hExpIndependent : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {omega | e omega ∈ B ∧
        (∀ i : Fin m, X (times i) omega ∈ A i)} =
        P {omega | e omega ∈ B} *
        P {omega | ∀ i : Fin m, X (times i) omega ∈ A i})
    (hPsi : ∀ (t : NNReal) (theta : Real),
      (∫ omega,
        Complex.exp (Complex.I *
          (↑(theta * X t omega) : Complex)) ∂P) =
        Complex.exp (-(↑(t : Real) : Complex) * psi theta))
    (hKappa : ∀ (alpha beta : Complex),
      0 ≤ alpha.re → 0 ≤ beta.re → ∀ t : NNReal,
      (∫ omega,
        let tau := inverseLocalTime Lup t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp (
          -alpha * (↑((tau.untopD 0 : NNReal) : Real) : Complex) -
          beta * (↑(runningMaximum X (tau.untopD 0) omega) : Complex))
          ∂P) =
        Complex.exp (-(↑(t : Real) : Complex) * kappa alpha beta))
    (hKappaHat : ∀ (alpha beta : Complex),
      0 ≤ alpha.re → 0 ≤ beta.re → ∀ t : NNReal,
      (∫ omega,
        let tau := inverseLocalTime Ldown t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp (
          -alpha * (↑((tau.untopD 0 : NNReal) : Real) : Complex) -
          beta * (↑(runningMaximum (fun s w => -X s w)
            (tau.untopD 0) omega) : Complex))
          ∂P) =
        Complex.exp (-(↑(t : Real) : Complex) * kappaHat alpha beta))
    (hKappaHolomorphic : ∀ alpha : Complex, 0 < alpha.re →
      DifferentiableOn Complex (fun beta => kappa alpha beta)
        {beta : Complex | 0 < beta.re})
    (hKappaHatHolomorphic : ∀ alpha : Complex, 0 < alpha.re →
      DifferentiableOn Complex (fun beta => kappaHat alpha beta)
        {beta : Complex | 0 < beta.re})
    (hKappaContinuous : ContinuousOn
      (fun ab : Complex × Complex => kappa ab.1 ab.2)
      {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re})
    (hKappaHatContinuous : ContinuousOn
      (fun ab : Complex × Complex => kappaHat ab.1 ab.2)
      {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re})
    (rho : Real) (hRho : 0 < rho ∧ rho < 1)
    (hPos : ∀ t : NNReal, 0 < t →
      P {w | 0 ≤ X t w} = ENNReal.ofReal rho) :
    ∃ cPlus cMinus : Real, 0 < cPlus ∧ 0 < cMinus ∧
      ∀ q : Real, 0 < q →
        kappa (q : Complex) 0 = ↑(cPlus*q^rho) ∧
        kappaHat (q : Complex) 0 = ↑(cMinus*q^(1-rho)) := by sorry
