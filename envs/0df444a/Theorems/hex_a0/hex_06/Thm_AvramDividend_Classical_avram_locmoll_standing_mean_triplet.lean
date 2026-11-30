-- Prove2me | Theorems.hex_a0.hex_06.Thm_AvramDividend_Classical_avram_locmoll_standing_mean_triplet
-- name    : AvramDividend.Classical.avram_locmoll_standing_mean_triplet
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:01:43.65401+00:00
-- url     : https://prove2.me/theorems/a0060cf1-a318-5dff-a12f-66049bafc99c
-- title:
--   Original Lévy process mean from its triplet under Standing, including infinite activity
-- statement:
--   The mean of each original Lévy increment equals time times the drift plus the signed first moment of the large negative jumps. Differentiate the Laplace transform at zero using integrable exponential quotients and the compensated small-jump estimate; no finite-activity assumption is necessary.
-- source:
--   Supporting theorem for 236ff61f-7bbe-42c7-a6d3-5936810eac48; generalises e82aa85f-f89e-4085-9d43-b32b94bb7757 using its existing proofs.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_standing_mean_triplet
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing) :
    ∀ t : ℝ≥0,
      (∫ ω, X.X t ω ∂P) =
        (t : ℝ) * (X.c + (∫ z in Iic (-1 : ℝ), z ∂X.ν)) := by sorry
