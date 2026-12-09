-- Prove2me | Theorems.hex_ce.hex_0f.Thm_Noba2021_Bridges_completedSpectrallyNegativeCore
-- name    : Noba2021.Bridges.completedSpectrallyNegativeCore
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:50:31.029911+00:00
-- url     : https://prove2.me/theorems/ce0f1483-3d34-5ab0-9258-ce7a08127fc3
-- title:
--   Exact completed spectrally negative core for scale-function reuse
-- statement:
--   Realize the constructed core in the classical risk-process interface, preserving all three triplet entries and the actual path almost surely.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_d1.hex_ad.Def_Kyprianou_Ch01_LevyTripletExponentTargeted
import Theorems.hex_d9.hex_d7.Thm_Kyprianou_Ch06_Bridges_spectrallyNegativeSourceToAvram
import Theorems.hex_b6.hex_d7.Thm_Noba2021_Bridges_levyProcessToChapterSixSource
import Theorems.hex_e6.hex_db.Thm_Noba2021_Bridges_targetedTripletToChapterSix
import Theorems.hex_1c.hex_4d.Thm_Noba2021_Bridges_rawLevyProcessCompletionTransfer
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.completedSpectrallyNegativeCore {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P) (hM : ∀ t, Measurable (X t))
    (S : LevyKhintchineTriple) (hneg : S.levyMeasure (Ici 0)=0)
    (hChar : ∀ t ξ, charFun (P.map (X t)) ξ =
      Complex.exp (((t:ℝ):ℂ)*Kyprianou.Ch01.levyTripleExponent S ξ)) :
    ∃ (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)))
      (L : SpectrallyNegativeLevy P.completion F),
      (∀ᵐ ω ∂P.completion, ∀ t, L.X t ω=X t ω) ∧
      L.c=S.drift ∧ L.σ^2=(S.gaussianVariance:ℝ) ∧ L.ν=S.levyMeasure := by sorry
