-- Prove2me | Theorems.hex_8f.hex_d8.Thm_rogozinActualStableWienerHopfExtensionV1
-- name    : rogozinActualStableWienerHopfExtensionV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:14:23.63951+00:00
-- url     : https://prove2.me/theorems/8fd848da-620b-5c9a-a085-f4f2b75cb894
-- title:
--   Actual stable Wiener–Hopf clocks have a common independent exponential extension
-- statement:
--   For a non-compound-Poisson real Lévy process with supplied dual admissible ladder clocks, stable marginal scaling and fixed weak positivity, construct an independent unit exponential extension on which the original complex ladder exponents remain actual. The exponents have the stable time powers, the characteristic boundary product with its two positive time constants, and the same closed half-plane continuity and vertical holomorphy on the original sample.
-- source:
--   Kyprianou (2006), Theorem 6.16 and Exercise 7.4, actual stable Wiener–Hopf transport on an independent exponential extension.

import Theorems.hex_0a.hex_4e.Thm_actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1
import Theorems.hex_8e.hex_b1.Thm_noncompoundExponentialClockExtensionPreservesLevyAndLocalTimesV1
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_a3.hex_9b.Thm_rogozinTimePowersOfActualWienerHopfFactorsV1
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_55.hex_ae.Def_Kyprianou_Ch06_AdmissibleWienerHopfFactor
import Theorems.hex_93.hex_c1.Thm_Kyprianou_Ch06_wienerHopfFactorisationAllFourPartsV2
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem rogozinActualStableWienerHopfExtensionV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (Lup Ldown : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hNonCompound : ¬ IsCompoundPoissonProcess P X)
    (hLup : IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hLdown : IsAdmissibleLocalTimeAtMaximum P F (fun s w => -X s w) Ldown)
    (psi : ℝ → ℂ)
    (hPsi : ∀ (t : NNReal) (theta : ℝ),
      (∫ w, Complex.exp (Complex.I * (↑(theta * X t w) : ℂ)) ∂P) =
        Complex.exp (-(↑(t : ℝ) : ℂ) * psi theta))
    (alpha rho : ℝ) (hRho : 0 < rho ∧ rho < 1)
    (hStable : ∀ t : NNReal, 0 < t → ∀ B : Set ℝ, MeasurableSet B →
      P {w | X t w ∈ B} = P {w | ((t:ℝ)^(1/alpha))*X 1 w ∈ B})
    (hPos : ∀ t : NNReal, 0 < t → P {w | 0 ≤ X t w} = ENNReal.ofReal rho) :
    let rbComplexLaw {W : Type} [MeasurableSpace W]
        (R : Measure W) (Y : NNReal → W → ℝ) (L : NNReal → W → NNReal)
        (k : ℂ → ℂ → ℂ) : Prop :=
      ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
        (MeasureTheory.integral R (fun w => let t := inverseLocalTime L r w
          if t = ⊤ then 0 else Complex.exp (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
            b * (↑(runningMaximum Y (t.untopD 0) w) : ℂ))))) =
          Complex.exp (-(↑(r : ℝ) : ℂ)*k a b)
    ∃ (ku kd : ℂ → ℂ → ℂ) (mu : Measure NNReal) (hmu : IsProbabilityMeasure mu),
      let Q := P.prod mu
      let F' (t : NNReal) := (F t).comap (Prod.fst : Omega × NNReal → Omega)
      let X' (t : NNReal) (z : Omega × NNReal) := X t z.1
      let N' (t : NNReal) (z : Omega × NNReal) := -X' t z
      let LU (t : NNReal) (z : Omega × NNReal) := Lup t z.1
      let LD (t : NNReal) (z : Omega × NNReal) := Ldown t z.1
      let e (z : Omega × NNReal) := z.2
      rbComplexLaw P X Lup ku ∧ rbComplexLaw P (fun t w => -X t w) Ldown kd ∧
      (ContinuousOn (fun ab : ℂ × ℂ => ku ab.1 ab.2) {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re}) ∧
      (ContinuousOn (fun ab : ℂ × ℂ => kd ab.1 ab.2) {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re}) ∧
      IsRealLevyProcess Q X' ∧
      IsAdmissibleLocalTimeAtMaximum Q F' X' LU ∧
      IsAdmissibleLocalTimeAtMaximum Q F' N' LD ∧
      (∀ t : NNReal, Q {z | t < e z} = ENNReal.ofReal (Real.exp (-(t:ℝ)))) ∧
      IndepFun e (fun z t => X' t z) Q ∧
      (∀ t : NNReal, 0 < t → ∀ B : Set ℝ, MeasurableSet B →
        Q {z | X' t z ∈ B} = Q {z | ((t:ℝ)^(1/alpha))*X' 1 z ∈ B}) ∧
      rbComplexLaw Q X' LU ku ∧ rbComplexLaw Q N' LD kd ∧
      ∃ cPlus cMinus : ℝ, 0 < cPlus ∧ 0 < cMinus ∧
        (∀ q : ℝ, 0 < q → ku (q:ℂ) 0 = ↑(cPlus*q^rho) ∧ kd (q:ℂ) 0 = ↑(cMinus*q^(1-rho))) ∧
        (∀ θ : ℝ, cPlus*cMinus * psi θ = ku 0 (-(Complex.I*(θ:ℂ))) * kd 0 (Complex.I*(θ:ℂ))) ∧
        (∀ a : ℂ, 0 ≤ a.re → DifferentiableOn ℂ (ku a) {b : ℂ | 0 < b.re}) ∧
        (∀ a : ℂ, 0 ≤ a.re → DifferentiableOn ℂ (kd a) {b : ℂ | 0 < b.re}) := by
  sorry
