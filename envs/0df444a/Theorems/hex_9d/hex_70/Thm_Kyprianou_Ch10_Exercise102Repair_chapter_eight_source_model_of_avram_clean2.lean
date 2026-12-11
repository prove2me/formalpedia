-- Prove2me | Theorems.hex_9d.hex_70.Thm_Kyprianou_Ch10_Exercise102Repair_chapter_eight_source_model_of_avram_clean2
-- name    : Kyprianou.Ch10.Exercise102Repair.chapter_eight_source_model_of_avram_clean2
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T16:40:20.352062+00:00
-- url     : https://prove2.me/theorems/9d708c10-d5a4-5a6e-8725-e5cc0f817602
-- title:
--   Kyprianou.Ch10.Exercise102Repair.chapter_eight_source_model_of_avram_clean (clean re-publication, second generation)
-- statement:
--   Use the genuine Lévy–Khintchine triple and preserve the path, law, and Laplace exponent.
-- source:
--   Kyprianou (2006), Chapter 10. -- clean re-publication of Kyprianou.Ch10.Exercise102Repair.chapter_eight_source_model_of_avram (original proof by WillR, submission 3c403d08-42f4-4610-8088-bb648839e49e); the historical rows that carried the four false-as-typed children are not reproduced. -- second-generation clean re-publication of Kyprianou.Ch10.Exercise102Repair.chapter_eight_source_model_of_avram_clean (original proof by WillR, submission 3c403d08-42f4-4610-8088-bb648839e49e); the historical rows that carried the false-as-typed children are not reproduced.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Analysis.SpecialFunctions.Sqrt

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Exercise102Repair.chapter_eight_source_model_of_avram_clean2 {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    (L : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (hLevy : ProbabilityTheory.IsLevyProcess L.X P)
    (hJ : Measurable (fun p : ℝ≥0 × Ω => L.X p.1 p.2))
    (hNA : ¬ ∀ᵐ w ∂P, Antitone (fun t : ℝ≥0 => L.X t w))
    (ψ : ℝ → ℝ) (hψ : ∀ θ : ℝ, 0 ≤ θ → ψ θ = L.ψ θ) :
    ∃ D : Kyprianou.Ch08.SpectrallyNegativeModel Ω P,
      D.X = L.X ∧
      Kyprianou.Ch08.IsLaplaceExponent (Kyprianou.Ch08.SpectrallyNegativeModel.toData P D) ψ := by sorry
