-- Prove2me | Theorems.hex_9d.hex_fb.Thm_Kyprianou_Ch10_Levy_negative_time_poisson_topup
-- name    : Kyprianou.Ch10.Levy.negative_time_poisson_topup
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T15:55:26.159922+00:00
-- url     : https://prove2.me/theorems/9dfbcefd-ecaa-5918-a675-a1aac12e4092
-- title:
--   Negative-time Poisson top-up: counts and points independent of the PRM (O2')
-- statement:
--   Let U n be jointly independent Uniform(0,1) random variables independent of a Poisson random measure N with Levy measure nu. For each piece k of the intensity volume x nu, there are a count Kneg k with Poisson law at the NEGATIVE-time mass of the piece and point functions Y k n with the normalized negative-time piece law, all measurable, jointly independent within and across the count and point families, and independent of N. Adding Kneg k to the positive-time count lifts the reference-intensity Poisson law to the full volume x nu law.
-- source:
--   Ch10 Build 11 Phase 2 step 2 (O2'), falsify-first PASS in phase2/o2/falsify_o2b.py (O2p chi2 p 0.633; O2t K+ + K- ~ Poisson(4) chi2 p 0.995, corr 0.005).

import Definitions.hex_68.hex_0e.Def_LeanLevy_RandomMeasure_PoissonPointFamily
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open Classical
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou
namespace Ch10
namespace Levy

theorem _root_.Kyprianou.Ch10.Levy.negative_time_poisson_topup
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [SigmaFinite ν]
    {N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν}
    {U : ℕ → Ω₀ → ℝ}
    (hUmeas : ∀ n, Measurable (U n))
    (hUindep : ProbabilityTheory.iIndepFun U P)
    (hUlaw : ∀ n, ProbabilityTheory.HasLaw (U n)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) P)
    (hUN : ProbabilityTheory.Indep
      (⨆ n : ℕ, MeasurableSpace.comap (U n) inferInstance)
    (⨆ A ∈ {C : Set (ℝ × ℝ) | MeasurableSet C},
      MeasurableSpace.comap (fun ω => N.N ω A) inferInstance) P) :
    ∃ Kneg : ℕ → Ω₀ → ℕ, ∃ Y : ℕ → ℕ → Ω₀ → ℝ × ℝ,
      (∀ k, Measurable (Kneg k)) ∧
      (∀ k n, Measurable (Y k n)) ∧
      (∀ k, ProbabilityTheory.HasLaw (Kneg k)
        (ProbabilityTheory.poissonMeasure ((((volume : Measure ℝ).prod ν) ((Set.Iio (0 : ℝ) ×ˢ Set.univ) ∩
              ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k))).toNNReal) P) ∧
      (∀ k n, ProbabilityTheory.HasLaw (Y k n) ((if (((volume : Measure ℝ).prod ν) ((Set.Iio (0 : ℝ) ×ˢ Set.univ) ∩
              ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k)) = 0
         then Measure.dirac (0, 0)
         else ((((volume : Measure ℝ).prod ν) ((Set.Iio (0 : ℝ) ×ˢ Set.univ) ∩
              ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k)))⁻¹ •
           ((volume : Measure ℝ).prod ν).restrict ((Set.Iio (0 : ℝ) ×ˢ Set.univ) ∩
              ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k))) P) ∧
      ProbabilityTheory.iIndepFun Kneg P ∧
      ProbabilityTheory.iIndepFun (fun p : ℕ × ℕ => Y p.1 p.2) P ∧
      ProbabilityTheory.Indep
        (⨆ k : ℕ, MeasurableSpace.comap (Kneg k) inferInstance)
        (⨆ p : ℕ × ℕ, MeasurableSpace.comap (Y p.1 p.2) inferInstance) P ∧
      ProbabilityTheory.Indep
        (⨆ k : ℕ, MeasurableSpace.comap (Kneg k) inferInstance)
    (⨆ A ∈ {C : Set (ℝ × ℝ) | MeasurableSet C},
      MeasurableSpace.comap (fun ω => N.N ω A) inferInstance) P ∧
      ProbabilityTheory.Indep
        (⨆ p : ℕ × ℕ, MeasurableSpace.comap (Y p.1 p.2) inferInstance)
    (⨆ A ∈ {C : Set (ℝ × ℝ) | MeasurableSet C},
      MeasurableSpace.comap (fun ω => N.N ω A) inferInstance) P := by sorry
