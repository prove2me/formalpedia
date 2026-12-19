-- Prove2me | Theorems.hex_5a.hex_91.Thm_PrimeGap186_band_insertion_length
-- name    : PrimeGap186.band_insertion_length
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T12:26:34.784687+00:00
-- url     : https://prove2.me/theorems/5a91d659-c7ec-55bf-be6a-428b06e24795
-- title:
--   Exact allowed length for a weighted fragment insertion
-- statement:
--   Insert a weighted atom at a location u in a positive band, with intensity du/u below the cap c. Weight the insertion by its mass in the band and require that the new configuration have total mass strictly below z. The resulting nonnegative integral is the positive part of the length from the lower endpoint to the least of the upper endpoint, the cap, and z minus the old mass.
-- source:
--   Single-band insertion subgoal, Input 3 for the bounded prime gap 186 mission. https://prove2.me/theorems/0a0a6d2b-57e3-5ea4-a661-e4d99801f56c . Definitions adapted from OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open scoped ENNReal

namespace PrimeGap186

theorem band_insertion_length (lo hi c z : ℝ) (hl : 0 < lo)
    (a : FiniteMeasure ℝ) :
    (∫⁻ u, let b := weightedEmpirical 1 (fun _ => u);
       (b : Measure ℝ) (Set.Ioc lo hi) *
         (if ((b + a).mass : ℝ) < z then (1:ℝ≥0∞) else 0)
      ∂((volume.restrict (Set.Ioc lo (min hi c))).withDensity
        (fun u : ℝ => ENNReal.ofReal (1 / u)))) =
    ENNReal.ofReal (min (min hi c) (z - (a.mass:ℝ)) - lo) := by sorry

end PrimeGap186
