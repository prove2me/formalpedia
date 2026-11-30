-- Prove2me | Theorems.hex_a9.hex_ad.Thm_Kyprianou_Ch05_exercise52SpectrallyPositiveRiskJointLawV2
-- name    : Kyprianou.Ch05.exercise52SpectrallyPositiveRiskJointLawV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T15:37:52.675437+00:00
-- url     : https://prove2.me/theorems/a9ad90f1-55e9-5038-aac6-7759bbdc0b8a
-- title:
--   Exercise 5.2: corrected defective record renewal joint risk law and ordinary comparison limit
-- statement:
--   For a spectrally positive bounded variation Levy risk process with finite positive jump mean smaller than its downward physical drift, prove passage positivity and the marked defective renewal law at every positive barrier, and normalise by the total crossing mass. The undershoot is measured relative to the last historical maximum, not the immediate pre-ruin reserve. Retain the valid finite-mean asymptotic for the ordinary compound Poisson comparison process separately; the source conditional comparison and universal conditional asymptotic are false.
-- source:
--   Kyprianou (2006), Exercise 5.2, pp. 134, 322–323; corrected using the defective ladder renewal argument, audit 27 November 2026

import Definitions.hex_ea.hex_26.Def_Kyprianou_Ch05_ChapterCertificateCorrectionsV2
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch05

/-- Exercise 5.2, corrected defective record renewal law,
ordinary comparison limit and historical minimum reserve. -/
theorem exercise52SpectrallyPositiveRiskJointLawV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y X Xleft : NNReal → Omega → Real)
    (triplet : ProbabilityTheory.LevyKhintchineTriple)
    (hLevy : ProbabilityTheory.IsLevyProcess Y P)
    (hLK : ∀ (t : NNReal) (xi : Real),
      charFun (P.map (Y t)) xi =
        Complex.exp (((t : Real) : Complex) *
          Kyprianou.Ch01.levyTripleExponent triplet xi))
    (hBV : triplet.gaussianVariance = 0 ∧
       (∫⁻ z in Set.Ioo (-1 : Real) 1,
         ENNReal.ofReal |z| ∂triplet.levyMeasure) < ⊤)
    (hPositiveJumps : triplet.levyMeasure (Set.Iio 0) = 0)
    (hDownwardDrift : ∀ᵐ omega : Omega ∂P,
      Tendsto (fun t : NNReal => Y t omega) atTop atBot)
    (m : Real)
    (hM : m =
       ∫ z in Set.Ioi (0 : Real),
         (triplet.levyMeasure (Set.Ioi z)).toReal ∂volume)
    (hMPositive : 0 < m)
    (hMFinite : IntegrableOn
      (fun z : Real => (triplet.levyMeasure (Set.Ioi z)).toReal)
      (Set.Ioi 0) volume)
    (d : Real)
    (hDrift : d = -(triplet.drift -
      ∫ z in Set.Ioo (-1 : Real) 1, z ∂triplet.levyMeasure))
    (hNetProfit : m < d)
    (F : Measure Real)
    (hJumpLaw : F = ascendingRecordJumpDistribution
      triplet.levyMeasure m)
    (deathX : Omega → WithTop NNReal)
    (hX : IsKilledSubordinator P X deathX 0)
    (hXCompoundPoisson : ∀ (t : NNReal) (theta : Real),
        0 ≤ theta →
          (∫ omega, Real.exp (-theta*X t omega) ∂P) =
            Real.exp (-(t : Real) *
              (∫ z in Set.Ioi 0,
                (1-Real.exp (-theta*z)) ∂F)))
    (hLeftX : IsLeftLimitVersion P X Xleft)

    :
    let r := m / d
    let convPow : Nat → Measure Real :=
      Nat.rec (Measure.dirac (0 : Real)) (fun _ mu => mu.conv F)
    let kernel : Real → Set Real → Set Real → Real :=
      fun x A B => r * ∑' n : Nat, r ^ n *
        (∫⁻ z in Set.Icc (0 : Real) x,
          ∫⁻ j in Set.Ioi (x-z),
            (Set.indicator {j : Real | z+j-x ∈ A ∧ x-z ∈ B}
              (fun _ : Real => (1 : ENNReal)) j)
              ∂F ∂(convPow n)).toReal
    (∀ x : Real, 0 < x →
      0 < (P {omega : Omega |
        PassageFinite Y (fun _ => (⊤ : WithTop NNReal)) x omega}).toReal ∧
      (P {omega : Omega | PassageFinite X deathX x omega}).toReal = 1 ∧
      (P {omega : Omega |
        PassageFinite Y (fun _ => (⊤ : WithTop NNReal)) x omega}).toReal =
          kernel x Set.univ Set.univ ∧
      (∀ A B : Set Real, MeasurableSet A → MeasurableSet B →
        (P {omega : Omega |
           PassageFinite Y (fun _ => (⊤ : WithTop NNReal)) x omega ∧
           passageOvershoot Y (fun _ => (⊤ : WithTop NNReal)) x omega ∈ A ∧
           x - runningSupremumBefore Y
             (passageFiniteTime Y
               (fun _ => (⊤ : WithTop NNReal)) x omega) omega ∈ B}).toReal =
          kernel x A B ∧
        conditionalRunningSupremumPair P Y
          (fun _ => (⊤ : WithTop NNReal)) x A B =
          kernel x A B / kernel x Set.univ Set.univ)) ∧
    ((IntegrableOn
       (fun z : Real => z * (triplet.levyMeasure (Set.Ioi z)).toReal)
       (Set.Ioi 0) volume) →
    ∀ u y : Real, 0 < u → 0 < y →
      Tendsto
        (fun x : Real =>
          (P {omega : Omega |
          PassageFinite X deathX x omega ∧
          passageOvershoot X deathX x omega ∈ Set.Ioi u ∧
          passageUndershoot X Xleft deathX x omega ∈ Set.Ioi y}).toReal)
        atTop
        (nhds
          ((∫ z in Set.Ioi (u+y),
              (F (Set.Ioi z)).toReal ∂volume) /
                (∫ z : Real, z ∂F))))
 := by
  sorry

end Kyprianou.Ch05
