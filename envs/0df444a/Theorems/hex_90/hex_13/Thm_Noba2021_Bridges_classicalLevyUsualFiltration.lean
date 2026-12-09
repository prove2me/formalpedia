-- Prove2me | Theorems.hex_90.hex_13.Thm_Noba2021_Bridges_classicalLevyUsualFiltration
-- name    : Noba2021.Bridges.classicalLevyUsualFiltration
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:45.43822+00:00
-- url     : https://prove2.me/theorems/90139e55-af91-5346-bf1f-c54a5fbd244d
-- title:
--   The classical spectrally negative Lévy model admits a usual filtration
-- statement:
--   Augment by ambient null sets and then take the right-continuous filtration, without changing the process or triplet.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_ba.hex_f5.Thm_AvramDividend_Classical_levy_indepIncrements_rightCont
import Theorems.hex_00.hex_cd.Thm_Noba2021_Bridges_indepAfterAddingNullSets
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.classicalLevyUsualFiltration {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [P.IsComplete] [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (X : SpectrallyNegativeLevy P F) :
    ∃ (G : Filtration ℝ≥0 mΩ) (Y : SpectrallyNegativeLevy P G),
      Y.X=X.X ∧ Y.c=X.c ∧ Y.σ=X.σ ∧ Y.ν=X.ν ∧ G.IsRightContinuous ∧
        ∀ A : Set Ω, P A=0 → MeasurableSet[G 0] A := by sorry
