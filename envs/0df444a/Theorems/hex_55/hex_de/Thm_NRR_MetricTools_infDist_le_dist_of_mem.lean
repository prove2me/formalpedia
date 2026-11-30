-- Prove2me | Theorems.hex_55.hex_de.Thm_NRR_MetricTools_infDist_le_dist_of_mem
-- name    : NRR.MetricTools.infDist_le_dist_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:53:08.489607+00:00
-- url     : https://prove2.me/theorems/55de37b6-9f18-584d-9884-d659430596ef
-- title:
--   Metric Tools: inf Dist le dist of mem
-- statement:
--   The distance to the set is bounded by the distance to any of its points.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Distance.lean#L46-L49
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Distance.lean#L46-L49

import Mathlib
import Definitions.hex_4f.hex_65.Def_NRR_Multivalued_Separator_Distance
set_option autoImplicit true
open NRR NRR.MetricTools
variable {Z : Type*} [MetricSpace Z]

theorem NRR.MetricTools.infDist_le_dist_of_mem
    {S : Set Z} {z s : Z} (hs : s ∈ S) :
    Metric.infDist z S ≤ dist z s := by sorry
