-- Prove2me | Theorems.hex_6d.hex_bf.Thm_Noba2021_Bridges_classicalCoreNoPositiveJumpsReal
-- name    : Noba2021.Bridges.classicalCoreNoPositiveJumpsReal
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:54.939745+00:00
-- url     : https://prove2.me/theorems/6dbfeb6c-55b7-54ed-ae3a-2baab36e20b8
-- title:
--   ClassicalCoreNoPositiveJumpsReal
-- statement:
--   Transfer the exact path or clock property in the first-mark renewal.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.classicalCoreNoPositiveJumpsReal {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (L : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (ω : Ω) (t l : ℝ) (ht : 0 < t)
    (h : Tendsto (fun u : ℝ => if u < 0 then 0 else L.X u.toNNReal ω) (𝓝[<] t) (𝓝 l)) :
    L.X t.toNNReal ω ≤ l := by sorry
