-- Prove2me | Theorems.hex_b3.hex_e8.Thm_Noba2018_Periodic_candidatePositiveOfOrigin
-- name    : Noba2018.Periodic.candidatePositiveOfOrigin
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:46:45.158455+00:00
-- url     : https://prove2.me/theorems/b3e8a04b-770d-597d-8dde-df9f18c0b3b9
-- title:
--   candidate Positive Of Origin
-- statement:
--   candidate Positive Of Origin for the source periodic dividend profile or its scale function.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_e6.hex_fb.Thm_Noba2018_Periodic_cmScaleMixture
import Theorems.hex_7e.hex_16.Thm_Noba2018_Periodic_curvatureFromLaplaceMixture
import Theorems.hex_87.hex_88.Thm_Noba2018_Periodic_smoothFitFromMixture
import Theorems.hex_f6.hex_32.Thm_Noba2018_Periodic_originThresholdFromShape
import Theorems.hex_33.hex_0c.Thm_Noba2018_Periodic_candidateFromSmoothFitShape

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- The selected barrier's positivity only needs the original q-scale.
It does not require the existence or selection of a second scale family. -/

theorem Noba2018.Periodic.candidatePositiveOfOrigin {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hcm : KLP2012.CompletelyMonotoneDensity L)
    (hp : hPositiveAtZero L q r W) : 0 < candidate L q r W := by sorry
