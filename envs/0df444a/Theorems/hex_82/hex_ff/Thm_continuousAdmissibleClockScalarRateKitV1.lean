-- Prove2me | Theorems.hex_82.hex_ff.Thm_continuousAdmissibleClockScalarRateKitV1
-- name    : continuousAdmissibleClockScalarRateKitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:50:48.02264+00:00
-- url     : https://prove2.me/theorems/82ffd5b4-cbee-5b52-8259-1f2603ed4af7
-- title:
--   Scalar Laplace rate of the actual regular inverse maximum clock
-- statement:
--   The scalar inverse of a continuous zero-start admissible maximum clock has a genuine regenerative subprobability law, strictly positive survival at every ladder level, and a real Laplace rate tending to infinity. No adaptation of the Lévy position process to the given clock filtration is required.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.7

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.NNReal.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
import Theorems.hex_3d.hex_c7.Thm_Kyprianou_Ch06_WorkerC_continuousInverseSequenceRegenerationWithoutCompleteness
import Theorems.hex_8b.hex_8b.Thm_bivariateLaplaceSubprobabilitySemigroupExponentV1
import Theorems.hex_8b.hex_e0.Thm_killedRegenerativeKernelConvolutionV1
import Theorems.hex_da.hex_cb.Thm_survivingBivariateLawKernelAnalyticInputsV1
import Theorems.hex_36.hex_3e.Thm_Kyprianou_Ch06_WorkerC_boundedLadderPathCadlag
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Order.LeftRightLim
open Set Filter MeasureTheory Kyprianou.Ch06
open scoped Topology NNReal Interval ENNReal BigOperators
set_option autoImplicit false

theorem continuousAdmissibleClockScalarRateKitV1
    {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Ω) (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0) :
    ∃ (G : NNReal → MeasurableSpace Ω) (Z : NNReal → Ω → NNReal × NNReal)
      (R : NNReal → Set Ω) (φ : ℝ → ℝ),
      Monotone G ∧ (∀ t, G t ≤ m) ∧
      (∀ t, @Measurable Ω (NNReal × NNReal) (G t) inferInstance (Z t)) ∧
      (∀ t, @MeasurableSet Ω (G t) (R t)) ∧
      Antitone R ∧
      (∀ᵐ w ∂P, ∀ t, Z t w = ((inverseLocalTime L t w).untopD 0,0) ∧
        (w ∈ R t ↔ inverseLocalTime L t w ≠ ⊤)) ∧
      (∀ s t, ∀ D : Set Ω, @MeasurableSet Ω (G s) D → ∀ B : Set (NNReal × NNReal),
        MeasurableSet B →
        P (D ∩ R (s+t) ∩ {w | Z (s+t) w - Z s w ∈ B}) =
          P (D ∩ R s) * P (R t ∩ Z t ⁻¹' B)) ∧
      (∀ t : NNReal, P (R t) ≠ 0) ∧
      (∀ (q : ℝ), 0 ≤ q → ∀ t : NNReal,
        (∫ w in R t, Real.exp (-q * ((Z t w).1:ℝ)) ∂P) = Real.exp (-(t:ℝ) * φ q)) ∧
      Tendsto φ atTop atTop := by sorry
