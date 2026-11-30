-- Prove2me | Theorems.hex_63.hex_50.Thm_AvramDividend_Classical_avram_locmoll_rightCont_levy_same_paths
-- name    : AvramDividend.Classical.avram_locmoll_rightCont_levy_same_paths
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:22:54.881467+00:00
-- url     : https://prove2.me/theorems/6350ac0f-30b9-547a-a879-0ab0e81c7f89
-- title:
--   Spectrally negative Lévy process on the right-continuous filtration
-- statement:
--   The same spectrally negative Lévy process and triplet satisfy all standing assumptions in the right-continuous filtration.
-- source:
--   Supporting 86a88792-93f3-4f00-b45d-6c5293c328a5; stopped strategy and positive-reserve translation.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_rightCont_levy_same_paths
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing) :
    ∃ Y : SpectrallyNegativeLevy P 𝓕.rightCont,
      Y.X = X.X ∧ Y.c = X.c ∧ Y.σ = X.σ ∧ Y.ν = X.ν ∧ Y.Standing := by sorry
