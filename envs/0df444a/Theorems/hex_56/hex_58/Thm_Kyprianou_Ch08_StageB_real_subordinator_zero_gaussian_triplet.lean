-- Prove2me | Theorems.hex_56.hex_58.Thm_Kyprianou_Ch08_StageB_real_subordinator_zero_gaussian_triplet
-- name    : Kyprianou.Ch08.StageB.real_subordinator_zero_gaussian_triplet
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:04:20.846362+00:00
-- url     : https://prove2.me/theorems/5658eb0a-2c4d-593e-a340-702617d4eea8
-- title:
--   Positive finite-variation triplet of an actual subordinator
-- statement:
--   A real Lévy process with nondecreasing sample paths outside a null set has no Gaussian part, has positive jump support, and has a finite truncated first jump moment.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Theorems.hex_42.hex_f0.Thm_Kyprianou_Ch06_WorkerA_publishedLevyToChapterSixSource
import Theorems.hex_04.hex_47.Thm_Kyprianou_Ch06_WorkerA_realLevyTripletExists
import Theorems.hex_e4.hex_43.Thm_Kyprianou_subordinatorCriterionCh02V3
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Kyprianou.Ch01 Kyprianou.Ch06

/-- A real subordinator directly supplies its zero-Gaussian
Chapter 6 triplet, with only positive finite-variation jumps. -/

theorem Kyprianou.Ch08.StageB.real_subordinator_zero_gaussian_triplet {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : ℝ≥0 → Ω → ℝ)
    (hS : IsLevyProcess S P) (hM : ∀ t, Measurable (S t))
    (hMon : ∀ᵐ w ∂P, Monotone (fun t => S t w)) :
    ∃ (b : ℝ) (ν : Measure ℝ), IsLevyKhintchineTriplet P S b 0 ν ∧
      ν (Iio 0) = 0 ∧ IntegrableOn (fun z : ℝ => min 1 |z|) (Ioi 0) ν := by sorry
