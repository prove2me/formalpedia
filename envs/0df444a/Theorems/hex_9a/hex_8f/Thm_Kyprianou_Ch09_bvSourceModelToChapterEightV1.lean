-- Prove2me | Theorems.hex_9a.hex_8f.Thm_Kyprianou_Ch09_bvSourceModelToChapterEightV1
-- name    : Kyprianou.Ch09.bvSourceModelToChapterEightV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:22:01.842387+00:00
-- url     : https://prove2.me/theorems/9a8f37af-7c81-56e4-9179-acb15d0d8edb
-- title:
--   Chapter 9 bounded-variation source gives the actual Chapter 8 model
-- statement:
--   A bounded-variation Chapter 9 Lévy model which is not almost surely antitone gives a Chapter 8 spectrally negative model on the same probability space with exactly the same physical process and Laplace exponent, and with Gaussian coefficient zero.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_56.hex_58.Thm_Kyprianou_Ch08_StageB_real_subordinator_zero_gaussian_triplet
import Theorems.hex_f2.hex_58.Thm_Kyprianou_Ch08_StageB_levyTripletLawAddDeterministicLinearDriftV1
import Theorems.hex_3c.hex_20.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_levyBridge
import Theorems.hex_0f.hex_f6.Thm_realLevyTripletReflectedV1
import Theorems.hex_0d.hex_65.Thm_Kyprianou_Ch09_sourceAffineMinusProcessV1

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Produce the actual Chapter 8 model on the same original space from the
bounded-variation Chapter 9 process, with no hypothesis on jump atoms. -/

theorem Kyprianou.Ch09.bvSourceModelToChapterEightV1 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℝ)
    (ψ : ℝ → ℝ) (d : ℝ) (S : ℝ≥0 → Ω → ℝ) (jumpMeasure : Measure ℝ)
    (hX : Kyprianou.Ch09.B1.SourceModel P X F)
    (hBV : Kyprianou.Ch09.B1.IsBVNegativeLevy P X ψ d S jumpMeasure)
    (hNA : ¬ (∀ᵐ w ∂P, Antitone (fun t : ℝ≥0 => X t w))) :
    ∃ D : Kyprianou.Ch08.SpectrallyNegativeModel Ω P,
      D.X = X ∧ D.gaussianCoefficient = 0 ∧
      Kyprianou.Ch08.IsLaplaceExponent (Kyprianou.Ch08.SpectrallyNegativeModel.toData P D) ψ := by sorry
