-- Prove2me | Theorems.hex_72.hex_a0.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_reference_gap_cell
-- name    : AdaptiveRefresh.Main.RAMImplementation.ram_reference_gap_cell
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T21:34:10.560839+00:00
-- url     : https://prove2.me/theorems/72a0d5e5-8d79-54f4-bac3-4d833586ee7c
-- title:
--   Uniform law on a geometric gap interval
-- statement:
--   Restricted to a specified first-success index, the reference gap draw has Lebesgue measure restricted to its corresponding geometric interval.

import Definitions.hex_89.hex_cf.Def_AdaptiveRefresh_Main_RAMTapeReplay
open VehicleRoutingSurvey.Routing MeasureTheory AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

theorem AdaptiveRefresh.Main.RAMImplementation.ram_reference_gap_cell (q : ℝ) (length j : ℕ) (hq : 0 < q) (hu : q < 1) (hl : 0 < length) (hj : j ≤ length) :
    Measure.map (fun ω => referenceGapDraw q ω length)
        (continuousTapeLaw.restrict {ω | referenceGapIndex q ω length = j}) =
      volume.restrict (if j < length then Set.Ico (q^(j+1)) (q^j) else Set.Ico 0 (q^j)) := by sorry
