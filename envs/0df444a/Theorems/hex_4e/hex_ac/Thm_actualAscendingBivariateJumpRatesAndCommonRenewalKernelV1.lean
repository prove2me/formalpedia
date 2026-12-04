-- Prove2me | Theorems.hex_4e.hex_ac.Thm_actualAscendingBivariateJumpRatesAndCommonRenewalKernelV1
-- name    : actualAscendingBivariateJumpRatesAndCommonRenewalKernelV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:40:30.966782+00:00
-- url     : https://prove2.me/theorems/4eac17ce-dc9a-59d2-9cfe-674cd17fc9eb
-- title:
--   actualAscendingBivariateJumpRatesAndCommonRenewalKernelV1
-- statement:
--   Automatically extracted helper theorem actualAscendingBivariateJumpRatesAndCommonRenewalKernelV1 from oversized parent candidate c6f4c181cbc3395ccc063350495648b4555e96d5d9cc7569142cf052688318e6.
-- source:
--   candidate-decomposition:cbac79cb-5529-58f9-9ea1-01cd4385b95f:c6f4c181cbc3395ccc063350495648b4555e96d5d9cc7569142cf052688318e6

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_f5.hex_06.Def_Kyprianou_Ch07_QuintuplePrePassageObservables
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06 Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem actualAscendingBivariateJumpRatesAndCommonRenewalKernelV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup Ldown : NNReal → Omega → NNReal)
    (b : Real) (sigma2 : NNReal)
    (Pi : Measure Real)
    (Uhat : Measure (NNReal × Real))
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hXTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hUp : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hDown : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum
      P F (fun t omega => -X t omega) Ldown)
    (hWienerHopfScale :
      Real.log
        (∫ omega,
          let tau := Kyprianou.Ch06.inverseLocalTime Lup 1 omega
          if tau = ⊤ then (0 : Real)
          else Real.exp (-((tau.untopD (0 : NNReal) : NNReal) : Real)) ∂P) *
      Real.log
        (∫ omega,
          let tau := Kyprianou.Ch06.inverseLocalTime Ldown 1 omega
          if tau = ⊤ then (0 : Real)
          else Real.exp (-((tau.untopD (0 : NNReal) : NNReal) : Real)) ∂P) = 1)
    (hUhat : ∀ B : Set (NNReal × Real), MeasurableSet B →
      Uhat B =
        ∫⁻ s : Real in Set.Ici 0,
          P {omega | let tau :=
            Kyprianou.Ch06.inverseLocalTime Ldown (Real.toNNReal s) omega
            tau ≠ ⊤ ∧
            ((tau.untopD 0),
             Kyprianou.Ch06.runningMaximum
                (fun t omega => -X t omega) (tau.untopD 0) omega) ∈ B}
          ∂volume) :

      ∃ (nuAsc : Measure (NNReal × ℝ)) (eta : ℝ),
        SigmaFinite Pi ∧ 0 ≤ eta ∧
        (∀ (At : Set NNReal), MeasurableSet At →
          ∃ U : Measure ℝ,
            (∀ x > (0:ℝ), U (Icc 0 x) ≠ 0 ∧ U (Icc 0 x) ≠ ⊤) ∧
            (∀ d > (0:ℝ), nuAsc {p | p.1 ∈ At ∧ d < p.2} < ⊤) ∧
            (∀ x y : ℝ, 0 < x → 0 < y →
              (∫⁻ g in Icc 0 x, nuAsc {p | p.1 ∈ At ∧ y+x-g < p.2} ∂U) =
                ∫⁻ g in Icc 0 x,
                  ∫⁻ p : NNReal × ℝ in {p | p.1 ∈ At ∧ 0 ≤ p.2},
                    Pi (Ioi (y+x-g+p.2)) ∂Uhat ∂U)) ∧
        (∀ (At : Set NNReal) (Ah : Set ℝ), MeasurableSet At → MeasurableSet Ah →
          (∀ z ∈ Ah, 0 < z) → ∀ h : ℝ, 0 < h →
            (∫⁻ omega,
            (∑' s : NNReal,
              if 0 < s ∧ s ≤ Real.toNNReal h then
                let tau := Kyprianou.Ch06.inverseLocalTime Lup s omega
                let tauLeft :=
                  Kyprianou.Ch06.inverseLocalTimeLeft Lup s omega
                if tau ≠ ⊤ ∧ tauLeft ≠ ⊤ ∧
                    ((tau.untopD 0 - tauLeft.untopD 0),
                     Kyprianou.Ch06.runningMaximum X (tau.untopD 0) omega -
                     sSup {a : Real | ∃ r : NNReal, r < s ∧
                       (Kyprianou.Ch06.inverseLocalTime Lup r omega) ≠ ⊤ ∧
                       a = Kyprianou.Ch06.runningMaximum X
                         ((Kyprianou.Ch06.inverseLocalTime Lup r omega).untopD 0) omega})
                      ∈ {zh | zh.1 ∈ At ∧ zh.2 ∈ Ah}
                then (1 : ENNReal) else 0
              else 0) ∂P) =
              (∫⁻ s : ℝ in Ioc 0 h,
                ENNReal.ofReal (Real.exp (-eta*s)) ∂volume) *
                nuAsc {p | p.1 ∈ At ∧ p.2 ∈ Ah}) := by sorry
