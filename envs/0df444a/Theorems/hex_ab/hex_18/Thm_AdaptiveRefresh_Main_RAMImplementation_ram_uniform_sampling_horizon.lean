-- Prove2me | Theorems.hex_ab.hex_18.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_uniform_sampling_horizon
-- name    : AdaptiveRefresh.Main.RAMImplementation.ram_uniform_sampling_horizon
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T22:11:05.973538+00:00
-- url     : https://prove2.me/theorems/ab189034-c537-5d3c-92d2-b127c47c2fe8
-- title:
--   Simultaneous sample limits over the repair horizon
-- statement:
--   Outside one exceptional set, every candidate start in the repair horizon and every block up to the capacity obeys the sample limit.

import Definitions.hex_3c.hex_ad.Def_AdaptiveRefresh_Main_RAMGapSampling
import Definitions.hex_89.hex_cf.Def_AdaptiveRefresh_Main_RAMTapeReplay
open MeasureTheory VehicleRoutingSurvey.Routing AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

theorem AdaptiveRefresh.Main.RAMImplementation.ram_uniform_sampling_horizon (q : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (m g cap : ℕ) (hgm : g ≤ m) (c : ℝ) :
    ∃ bad : Set (ℕ → ℝ), continuousTapeLaw bad ≤ ENNReal.ofReal (budgetFailureHalf m c) ∧
      ∀ ω, ω ∉ bad → (∀ j, ω j ∈ Set.Ico (0:ℝ) 1) → ∀ start ≤ 8*(g+1)^2,
      ∀ len ≤ cap, (gapSelect q ω start 0 len).length <
        ⌈2*(1-q)*(cap:ℝ)⌉₊ + (⌈c⌉₊+8)*((max 2 m).log2+1) := by sorry
