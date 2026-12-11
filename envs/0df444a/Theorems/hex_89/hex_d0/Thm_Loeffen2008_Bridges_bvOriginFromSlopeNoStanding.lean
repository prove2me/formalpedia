-- Prove2me | Theorems.hex_89.hex_d0.Thm_Loeffen2008_Bridges_bvOriginFromSlopeNoStanding
-- name    : Loeffen2008.Bridges.bvOriginFromSlopeNoStanding
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T23:35:09.405943+00:00
-- url     : https://prove2.me/theorems/89d03997-5d64-5f72-bf3f-5322f54cfc2a
-- title:
--   BV scale at the origin without a first-moment hypothesis
-- statement:
--   For a nonmonotone bounded-variation spectrally negative Lévy process, the q-scale value at zero is the reciprocal of its physical drift.
-- source:
--   Loeffen (2008), Lemma 5; https://arxiv.org/abs/0811.1862

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Loeffen2008.Bridges.bvOriginFromSlopeNoStanding {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ X.HasMonotonePaths) (hb : X.BoundedVariation)
    (q : ℝ) (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
    X.drift * W 0 = 1 := by sorry
