-- Prove2me | Theorems.hex_92.hex_2f.Thm_Kyprianou_Ch10_Exercise102Repair_chapter_eight_source_model_of_avram_clean
-- name    : Kyprianou.Ch10.Exercise102Repair.chapter_eight_source_model_of_avram_clean
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T15:04:38.019772+00:00
-- url     : https://prove2.me/theorems/922f4684-be2f-5bdd-b080-4f0e79992cf8
-- title:
--   Kyprianou.Ch10.Exercise102Repair.chapter_eight_source_model_of_avram (clean re-publication)
-- statement:
--   Use the genuine Lévy–Khintchine triple and preserve the path, law, and Laplace exponent.
-- source:
--   Kyprianou (2006), Chapter 10. -- clean re-publication of Kyprianou.Ch10.Exercise102Repair.chapter_eight_source_model_of_avram (original proof by WillR, submission 3c403d08-42f4-4610-8088-bb648839e49e); the historical rows that carried the four false-as-typed children are not reproduced.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Analysis.SpecialFunctions.Sqrt

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Exercise102Repair.chapter_eight_source_model_of_avram_clean {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    (L : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (hLevy : ProbabilityTheory.IsLevyProcess L.X P)
    (hJ : Measurable (fun p : ℝ≥0 × Ω => L.X p.1 p.2))
    (hNA : ¬ ∀ᵐ w ∂P, Antitone (fun t : ℝ≥0 => L.X t w))
    (ψ : ℝ → ℝ) (hψ : ∀ θ : ℝ, 0 ≤ θ → ψ θ = L.ψ θ) :
    ∃ D : Kyprianou.Ch08.SpectrallyNegativeModel Ω P,
      D.X = L.X ∧
      Kyprianou.Ch08.IsLaplaceExponent (Kyprianou.Ch08.SpectrallyNegativeModel.toData P D) ψ := by sorry
