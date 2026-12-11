-- Prove2me | Theorems.hex_d7.hex_a1.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_gap_tail
-- name    : AdaptiveRefresh.Main.RAMImplementation.ram_gap_tail
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T22:09:35.859514+00:00
-- url     : https://prove2.me/theorems/d7a1ec93-9a37-5c6a-9295-fb87115bfb45
-- title:
--   Tail bound for the geometric skip sampler
-- statement:
--   At a fixed starting coordinate, the probability that the sampler returns at least the threshold number of positions is bounded by its base-two exponential moment.

import Definitions.hex_3c.hex_ad.Def_AdaptiveRefresh_Main_RAMGapSampling
import Definitions.hex_89.hex_cf.Def_AdaptiveRefresh_Main_RAMTapeReplay
open MeasureTheory VehicleRoutingSurvey.Routing AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

theorem AdaptiveRefresh.Main.RAMImplementation.ram_gap_tail (q : ℝ) (length start offset threshold : ℕ)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    continuousTapeLaw {ω | threshold ≤ (gapSelect q ω start offset length).length} ≤
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ threshold * (2-q) ^ length) := by sorry
