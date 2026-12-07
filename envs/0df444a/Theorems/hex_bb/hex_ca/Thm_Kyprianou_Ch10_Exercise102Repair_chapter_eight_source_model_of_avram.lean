-- Prove2me | Theorems.hex_bb.hex_ca.Thm_Kyprianou_Ch10_Exercise102Repair_chapter_eight_source_model_of_avram
-- name    : Kyprianou.Ch10.Exercise102Repair.chapter_eight_source_model_of_avram
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T21:06:24.351811+00:00
-- url     : https://prove2.me/theorems/bbca3c1d-b990-5995-b254-fd643dda0630
-- title:
--   Actual Chapter 8 model from an Avram spectrally negative driver
-- statement:
--   Use the genuine Lévy–Khintchine triple and preserve the path, law, and Laplace exponent.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Analysis.SpecialFunctions.Sqrt

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Exercise102Repair.chapter_eight_source_model_of_avram {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    (L : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (hLevy : ProbabilityTheory.IsLevyProcess L.X P)
    (hJ : Measurable (fun p : ℝ≥0 × Ω => L.X p.1 p.2))
    (hNA : ¬ ∀ᵐ w ∂P, Antitone (fun t : ℝ≥0 => L.X t w))
    (ψ : ℝ → ℝ) (hψ : ∀ θ : ℝ, 0 ≤ θ → ψ θ = L.ψ θ) :
    ∃ D : Kyprianou.Ch08.SpectrallyNegativeModel Ω P,
      D.X = L.X ∧
      Kyprianou.Ch08.IsLaplaceExponent (Kyprianou.Ch08.SpectrallyNegativeModel.toData P D) ψ := by sorry
