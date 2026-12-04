-- Prove2me | Theorems.hex_c2.hex_78.Thm_stablePowerTripleRectangleFromActualQuintupleLawV1
-- name    : stablePowerTripleRectangleFromActualQuintupleLawV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:28:21.335578+00:00
-- url     : https://prove2.me/theorems/c278d73a-1543-5393-81df-c4d678c29011
-- title:
--   Stable first-passage triple law up to its positive constant
-- statement:
--   Given the actual normalized ladder witnesses of the quintuple law, their stable height densities and the positive Lévy jump density, absence of creeping gives the triple first-passage event on its full spatial support. Taking both time windows to be unrestricted yields the rectangular stable power density up to the product of the three density constants.
-- source:
--   Kyprianou (2006), Exercise 7.4(iv): spatial restriction of Theorem 7.7.

import Theorems.hex_ae.hex_a4.Thm_Kyprianou_Ch07_quintupleFirstPassageLaw
import Theorems.hex_a5.hex_8a.Thm_noCreepingTripleEventEqualsSupportedQuintupleRectangleV1
import Theorems.hex_91.hex_0a.Thm_stableSpatialPowerShapeFromQuintupleKernelV1
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open MeasureTheory Set
open scoped ENNReal NNReal
set_option autoImplicit false

theorem stablePowerTripleRectangleFromActualQuintupleLawV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X Xleft : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup Ldown : NNReal → Omega → NNReal)
    (b : Real) (sigma2 : NNReal)
    (Pi : Measure Real)
    (U Uhat : Measure (NNReal × Real))
    (Psi : Real → Complex)
    (kappaUp kappaDown : Complex → Complex)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hLeft : Kyprianou.Ch05.IsLeftLimitVersion P X Xleft)
    (hUp : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hDown : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum
       P F (fun t omega => -X t omega) Ldown)
    (hUPotential : ∀ C : Set (NNReal × Real), MeasurableSet C →
       U C = ∫⁻ s : Real in Set.Ici 0,
         P {omega | let tau :=
           Kyprianou.Ch06.inverseLocalTime Lup (Real.toNNReal s) omega
           tau ≠ ⊤ ∧
           ((tau.untopD 0),
            Kyprianou.Ch06.runningMaximum X (tau.untopD 0) omega) ∈ C}
          ∂volume)
    (hUhatPotential : ∀ C : Set (NNReal × Real), MeasurableSet C →
       Uhat C = ∫⁻ s : Real in Set.Ici 0,
         P {omega | let tau :=
           Kyprianou.Ch06.inverseLocalTime Ldown (Real.toNNReal s) omega
           tau ≠ ⊤ ∧
           ((tau.untopD 0),
            Kyprianou.Ch06.runningMaximum
              (fun t omega => -X t omega) (tau.untopD 0) omega) ∈ C}
          ∂volume)
    (hPsi : ∀ (t : NNReal) (theta : Real),
      (∫ omega, Complex.exp
        (Complex.I * (↑(theta * X t omega) : Complex)) ∂P) =
       Complex.exp (-(↑(t : Real) : Complex) * Psi theta))
    (hUpCharacteristic : ∀ (t : NNReal) (theta : Real),
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Lup t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp
          (Complex.I * (theta : Complex) *
            (↑(Kyprianou.Ch06.runningMaximum X
              (tau.untopD 0) omega) : Complex)) ∂P) =
        Complex.exp (-((t : Real) : Complex) *
          kappaUp (-(Complex.I * (theta : Complex)))))
    (hDownCharacteristic : ∀ (t : NNReal) (theta : Real),
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Ldown t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp
          (-(Complex.I * (theta : Complex)) *
            (↑(Kyprianou.Ch06.runningMaximum
              (fun s w => -X s w) (tau.untopD 0) omega) : Complex)) ∂P) =
        Complex.exp (-((t : Real) : Complex) *
          kappaDown (Complex.I * (theta : Complex))))
    (hWienerHopfNormalisation : ∀ theta : Real,
      kappaUp (-(Complex.I * (theta : Complex))) *
        kappaDown (Complex.I * (theta : Complex)) = Psi theta)
    [SFinite Pi]
    (a d α C E J : ℝ) (hC : 0 < C) (hE : 0 < E) (hJ : 0 < J)
    (hUpDensity : U.map Prod.snd = (volume.restrict (Ioi (0:ℝ))).withDensity
      (fun u : ℝ => ENNReal.ofReal (C*u^(a-1))))
    (hDownDensity : Uhat.map Prod.snd = (volume.restrict (Ioi (0:ℝ))).withDensity
      (fun u : ℝ => ENNReal.ofReal (E*u^(d-1))))
    (hJumpDensity : Pi.restrict (Ioi 0) = (volume.restrict (Ioi (0:ℝ))).withDensity
      (fun z : ℝ => ENNReal.ofReal (J*z^(-α-1))))
    (hOver : ∀ x : ℝ, 0 < x → ∀ᵐ w ∂P, let death : Omega → WithTop NNReal := fun _ => ⊤
      Kyprianou.Ch05.PassageFinite X death x w →
        0 < X (Kyprianou.Ch05.passageFiniteTime X death x w) w - x) :
    ∀ x : ℝ, 0 < x →
      ∀ (Au Av Ay : Set ℝ), MeasurableSet Au → MeasurableSet Av → MeasurableSet Ay →
      P {w | let death : Omega → WithTop NNReal := fun _ => ⊤
        let t := Kyprianou.Ch05.passageFiniteTime X death x w
        Kyprianou.Ch05.PassageFinite X death x w ∧
        X t w-x ∈ Au ∧ x-Xleft t w ∈ Av ∧
          x-Kyprianou.Ch07.maximumBeforeUpcrossing X x w ∈ Ay}
      = ENNReal.ofReal (C*E*J) *
        (∫⁻ y : ℝ in Ay ∩ Icc 0 x,
          (∫⁻ v : ℝ in Av ∩ Ici y,
            (∫⁻ u : ℝ in Au ∩ Ioi 0,
              ENNReal.ofReal ((x-y)^(a-1)*(v-y)^(d-1)/((v+u)^(1+α))) ∂volume) ∂volume) ∂volume) := by sorry
