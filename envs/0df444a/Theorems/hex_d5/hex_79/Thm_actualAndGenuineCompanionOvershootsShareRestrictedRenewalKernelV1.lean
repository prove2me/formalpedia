-- Prove2me | Theorems.hex_d5.hex_79.Thm_actualAndGenuineCompanionOvershootsShareRestrictedRenewalKernelV1
-- name    : actualAndGenuineCompanionOvershootsShareRestrictedRenewalKernelV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T01:22:17.13365+00:00
-- url     : https://prove2.me/theorems/d579d8b4-0ed2-5ce3-9f3a-2900b9a30e31
-- title:
--   Original and genuine ladder overshoots identify the same restricted renewal kernel
-- statement:
--   With the actual normalized shared ladder data, the genuine joint Lévy height tails and the original descending renewal convolution agree against the same ascending restricted height renewal measure, which is positive and finite on each positive height band.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Topology.Instances.NNReal.Lemmas
import Theorems.hex_04.hex_76.Thm_actualOriginalPositiveOvershootSelectedTimeKernelFromUnitTimeNormalisationV1
import Theorems.hex_0a.hex_4e.Thm_actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_32.hex_cd.Thm_actualAscendingPotentialAgreesWithGenuineKilledLadderPotentialV1
import Theorems.hex_23.hex_25.Thm_realLevyRunningMaximumPathwiseControlsV1
import Theorems.hex_59.hex_5a.Thm_actualAscendingTimeTiltFiniteFromUnitTimeClockNormalizationV1
import Theorems.hex_83.hex_a6.Thm_commonAscendingRenewalUnitTimeBandPositiveFiniteV1
import Theorems.hex_4c.hex_f6.Thm_sameRawStoppedLawEquatesSelectedActualAndModelOvershootsV1
import Theorems.hex_b8.hex_bd.Thm_nonnegativeGenuineLadderSelectedOvershootKernelV1
import Mathlib.MeasureTheory.Measure.NullMeasurable
open Set Filter MeasureTheory
open scoped ENNReal NNReal
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch05 Kyprianou.Ch06
open scoped ENNReal NNReal Classical

theorem actualAndGenuineCompanionOvershootsShareRestrictedRenewalKernelV1
    {Ω Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : Measure Γ) [IsProbabilityMeasure Q]
    (X : NNReal → Ω → ℝ) (F : NNReal → MeasurableSpace Ω)
    (Lup Ldown : NNReal → Ω → NNReal)
    (b : ℝ) (sigma2 : NNReal) (Pi : Measure ℝ) (Uhat : Measure (NNReal × ℝ))
    (hX : IsRealLevyProcess P X) (hNC : ¬ IsCompoundPoissonProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hUp : IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hDown : IsAdmissibleLocalTimeAtMaximum P F (fun t w => -X t w) Ldown)
    (hScale : Real.log (∫ w, let t := inverseLocalTime Lup 1 w
        if t = ⊤ then (0:ℝ) else Real.exp (-((t.untopD 0:NNReal):ℝ)) ∂P) *
      Real.log (∫ w, let t := inverseLocalTime Ldown 1 w
        if t = ⊤ then (0:ℝ) else Real.exp (-((t.untopD 0:NNReal):ℝ)) ∂P) = 1)
    (hUhat : ∀ B : Set (NNReal × ℝ), MeasurableSet B →
      Uhat B = ∫⁻ s : ℝ in Ici 0, P {w | let t := inverseLocalTime Ldown s.toNNReal w
        t ≠ ⊤ ∧ (t.untopD 0,runningMaximum (fun t w => -X t w) (t.untopD 0) w) ∈ B} ∂volume)
    (Z : NNReal → Γ → NNReal × NNReal) (E : Γ → WithTop NNReal)
    (η dT dH : ℝ) (ν : Measure (ℝ × ℝ))
    (hZ : IsBivariateSubordinator Q Z) (hZ0 : ∀ w, Z 0 w = (0,0))
    (hEm : Measurable E) (hE0 : Q {w | (0:WithTop NNReal) < E w} = 1)
    (hν0 : ν {(0,0)} = 0)
    (hBiv : IsKilledBivariateSubordinator Q
      (fun t w => ((Z t w).1:ℝ)) (fun t w => ((Z t w).2:ℝ)) E η dT dH ν)
    (hStat : ∀ s t : NNReal,
      Q.map (fun w => (((Z (s+t) w).1:ℝ)-(Z s w).1,((Z (s+t) w).2:ℝ)-(Z s w).2)) =
        Q.map (fun w => (((Z t w).1:ℝ),((Z t w).2:ℝ))))
    (hInd : ∀ (n : ℕ) (ts : Fin (n+1) → NNReal), Monotone ts →
      iIndepFun (fun i : Fin n => fun w =>
        (((Z (ts i.succ) w).1:ℝ)-(Z (ts i.castSucc) w).1,
          ((Z (ts i.succ) w).2:ℝ)-(Z (ts i.castSucc) w).2)) Q) :
    let Ωc := NullMeasurableSpace Ω P
    let Xc (t : NNReal) (w : Ωc) := X t w
    let Fc (t : NNReal) : MeasurableSpace Ωc := F t
    let Lc (t : NNReal) (w : Ωc) := Lup t w
    let D (w : Ωc) := sSup ((fun t : NNReal => (Lc t w:WithTop NNReal)) '' univ)
    let A (w : Ωc) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (s:WithTop NNReal) < D w then
        (inverseLocalTime Lc s w,(runningMaximum Xc ((inverseLocalTime Lc s w).untopD 0) w).toNNReal)
      else (⊤,⊤)
    let B (w : Γ) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (s:WithTop NNReal) < E w then (((Z s w).1:WithTop NNReal),((Z s w).2:WithTop NNReal)) else (⊤,⊤)
    let nν := ν.map (fun z : ℝ × ℝ => (z.1.toNNReal,z.2))
    IsRealLevyProcess P.completion Xc → IsAdmissibleLocalTimeAtMaximum P.completion Fc Xc Lc →
    Measurable D → Measurable A → Measurable B →
    Measure.map A P.completion = Measure.map B Q →
    Measure.map (fun w => (D w,A w)) P.completion = Measure.map (fun w => (E w,B w)) Q →
    ∀ (At : Set NNReal), MeasurableSet At → ∃ U : Measure ℝ,
      (∀ x > (0:ℝ), U (Icc 0 x) ≠ 0 ∧ U (Icc 0 x) ≠ ⊤) ∧
      (∀ d > (0:ℝ), nν {p | p.1 ∈ At ∧ d < p.2} < ⊤) ∧
      (∀ x y : ℝ, 0 < x → 0 < y →
        (∫⁻ g in Icc 0 x, nν {p | p.1 ∈ At ∧ y+x-g < p.2} ∂U) =
          ∫⁻ g in Icc 0 x,
            ∫⁻ p : NNReal × ℝ in {p | p.1 ∈ At ∧ 0 ≤ p.2}, Pi (Ioi (y+x-g+p.2)) ∂Uhat ∂U) := by sorry
