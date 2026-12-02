-- Prove2me | Theorems.hex_94.hex_33.Thm_Kyprianou_Ch04_fullPredictablePhysicalL2CoreNoPastV1
-- name    : Kyprianou.Ch04.fullPredictablePhysicalL2CoreNoPastV1
-- status  : Open
-- author  : @pageman
-- created : 2026-12-01T07:27:03.236408+00:00
-- url     : https://prove2.me/theorems/9433b0d6-feef-5427-9074-6665b194757c
-- title:
--   Full predictable physical L2 core without past-adaptedness
-- statement:
--   The compensated Poisson L2 isometry for predictable integrands, assuming only future-independence of the Poisson random measure with respect to the filtration: for every predictable real kernel g in L2 of a predictable clock measure mu representing both the random and the intensity integrals over [0,t], the compensated integral X has integrable square and its second moment equals the expected integrated square against the reference intensity. This is fullPredictablePhysicalL2Core with the past-adaptedness hypothesis (measurability of past counts in F u) removed; it is the single open crux in the reduction of exercise44CompensatedJumpL2IsometryV2 to its proved V3 sibling. The classical proof approximates g by elementary predictable processes, where the isometry follows from future-independence alone, and extends by L2 density in the clock measure.
-- source:
--   Kyprianou (2006), Fluctuations of Levy Processes, Exercise 4.4; crux child of Kyprianou.Ch04.exercise44CompensatedJumpL2IsometryV2 (V3 sibling Kyprianou.Ch04.exercise44CompensatedJumpL2IsometryV3 is Proved using fullPredictablePhysicalL2Core, which assumes past-adaptedness)

import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_20.hex_6e.Def_Kyprianou_Ch04_PoissonCompensationSetting
open MeasureTheory Filter LevyStochCalc.Poisson Kyprianou.Ch04
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The full physical compensated Poisson isometry for integrable predictable L2 kernels, without past-adaptedness of the random measure. -/
theorem Kyprianou.Ch04.fullPredictablePhysicalL2CoreNoPastV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (nu : Measure ℝ) [SigmaFinite nu]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (N : PoissonRandomMeasure.{0,0,0} P nu)
    (hFuture : IsFutureIndependentPoissonMeasure P nu F N)
    (t : NNReal)
    [mAll : MeasurableSpace ((NNReal × Omega) × ℝ)]
    (hAll : mAll = F.predictable.prod (inferInstance : MeasurableSpace ℝ))
    (mu : Measure ((NNReal × Omega) × ℝ))
    (hClock : ∀ f : ((NNReal × Omega) × ℝ) → ENNReal, Measurable f →
      AEMeasurable (fun w => ∫⁻ z in Set.Icc (0 : ℝ) (t : ℝ) ×ˢ Set.univ,
        f ((z.1.toNNReal,w),z.2) ∂(N.N w)) P ∧
      AEMeasurable (fun w => ∫⁻ z in Set.Icc (0 : ℝ) (t : ℝ) ×ˢ Set.univ,
        f ((z.1.toNNReal,w),z.2) ∂referenceIntensity nu) P ∧
      (∫⁻ p, f p ∂mu) = (∫⁻ w, ∫⁻ z in Set.Icc (0 : ℝ) (t : ℝ) ×ˢ Set.univ,
        f ((z.1.toNNReal,w),z.2) ∂(N.N w) ∂P) ∧
      (∫⁻ p, f p ∂mu) = (∫⁻ w, ∫⁻ z in Set.Icc (0 : ℝ) (t : ℝ) ×ˢ Set.univ,
        f ((z.1.toNNReal,w),z.2) ∂referenceIntensity nu ∂P))
    (g : ((NNReal × Omega) × ℝ) → ℝ) (hgm : Measurable g)
    (hgi : Integrable g mu) (hg : MemLp g 2 mu) :
    let V := Set.Icc (0 : ℝ) (t : ℝ) ×ˢ (Set.univ : Set ℝ)
    let X := fun w => (∫ z in V, g ((z.1.toNNReal,w),z.2) ∂(N.N w)) -
      ∫ z in V, g ((z.1.toNNReal,w),z.2) ∂referenceIntensity nu
    Integrable (fun w => (X w)^2) P ∧
      (∫ w, (X w)^2 ∂P) = ∫ w, ∫ z in V,
        (g ((z.1.toNNReal,w),z.2))^2 ∂referenceIntensity nu ∂P := by
  sorry
