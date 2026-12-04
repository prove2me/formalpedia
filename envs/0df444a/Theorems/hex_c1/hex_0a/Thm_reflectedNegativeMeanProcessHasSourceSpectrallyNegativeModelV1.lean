-- Prove2me | Theorems.hex_c1.hex_0a.Thm_reflectedNegativeMeanProcessHasSourceSpectrallyNegativeModelV1
-- name    : reflectedNegativeMeanProcessHasSourceSpectrallyNegativeModelV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T16:49:13.25463+00:00
-- url     : https://prove2.me/theorems/c10a5af2-a096-52d1-b834-47b471ea7397
-- title:
--   Reflecting a negative-mean process into the spectrally negative source model
-- statement:
--   For a spectrally positive Lévy process with negative finite mean, its negative has a version on the same probability space that is a Chapter 8 spectrally negative model, with its unit-time mean negated.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.16(ii)

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_07.hex_b3.Thm_Kyprianou_Ch06_Bridges_realLevyProcessToLeanLevyAEV1
import Theorems.hex_35.hex_33.Thm_Kyprianou_Ch06_Bridges_negRealLevyProcessV2
import Theorems.hex_0f.hex_f6.Thm_realLevyTripletReflectedV1
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
open MeasureTheory ProbabilityTheory
open scoped NNReal
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06 Kyprianou.Ch08
open scoped ENNReal NNReal Topology

theorem reflectedNegativeMeanProcessHasSourceSpectrallyNegativeModelV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (b : ℝ) (s : NNReal) (Pi : Measure ℝ)
    (hX : IsRealLevyProcess P X)
    (hT : IsLevyKhintchineTriplet P X b s Pi)
    (hSpec : Pi (Iio 0) = 0)
    (hInt : Integrable (X 1) P) (hNeg : (∫ w, X 1 w ∂P) < 0) :
    ∃ D : SpectrallyNegativeModel Omega P,
      (∀ t, Measurable (D.X t)) ∧
      (∀ᵐ w ∂P, ∀ t, D.X t w = -X t w) ∧
      Integrable (D.X 1) P ∧ (∫ w, D.X 1 w ∂P) = -(∫ w, X 1 w ∂P) := by sorry
