-- Prove2me | Theorems.hex_d7.hex_ec.Thm_realLevyUnboundedVariationHasCommonClosedRegularLocalTimesV1
-- name    : realLevyUnboundedVariationHasCommonClosedRegularLocalTimesV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T06:39:33.90372+00:00
-- url     : https://prove2.me/theorems/d7ec83fe-020c-5491-ab69-6522e8d0c689
-- title:
--   Unbounded variation gives two actual admissible ladder clocks on one completed natural filtration
-- statement:
--   For a non-compound real Lévy process on a complete probability space, if its Gaussian coefficient is nonzero or its small jumps have infinite absolute mass, the origin is regular for the closed positive half-line for both the process and its reflection. Their actual admissible maximum clocks can be chosen on the same completed natural filtration. No moment, oscillation or normalization of the clocks is required.
-- source:
--   Kyprianou (2006), Chapter 6 regularity/local-time results, applied to Chapter 7 Theorem 7.11.

import Theorems.hex_e2.hex_f1.Thm_Kyprianou_Ch06_positiveHalfLineRegularityClassification
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_0f.hex_f6.Thm_realLevyTripletReflectedV1
import Theorems.hex_41.hex_c0.Thm_simultaneousRegularAdmissibleLaddersOnCompletedNaturalFiltrationV1
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
open MeasureTheory Filter Set ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem realLevyUnboundedVariationHasCommonClosedRegularLocalTimesV1
    {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Ω → ℝ) (b : ℝ) (sigma2 : NNReal) (ν : Measure ℝ)
    (hX : IsRealLevyProcess P X) (hNC : ¬ IsCompoundPoissonProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 ν)
    (hUV : ¬ (sigma2 = 0 ∧
      (∫⁻ z : ℝ in {z | |z| < 1}, ENNReal.ofReal |z| ∂ν) < ⊤)) :
    IsRegularFor P X 0 (Ici 0) ∧
    IsRegularFor P (fun t w => -X t w) 0 (Ici 0) ∧
    ∃ (F : Filtration NNReal m) (Lup Ldown : NNReal → Ω → NNReal),
      Kyprianou.Ch03.IsCompletedNaturalFiltration P (fun t w => if t=0 then 0 else X t w) F ∧
      IsAdmissibleLocalTimeAtMaximum P (fun t => F t) X Lup ∧
      IsAdmissibleLocalTimeAtMaximum P (fun t => F t) (fun t w => -X t w) Ldown := by sorry
