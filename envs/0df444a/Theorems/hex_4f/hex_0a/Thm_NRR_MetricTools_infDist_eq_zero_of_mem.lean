-- Prove2me | Theorems.hex_4f.hex_0a.Thm_NRR_MetricTools_infDist_eq_zero_of_mem
-- name    : NRR.MetricTools.infDist_eq_zero_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:04:10.203793+00:00
-- url     : https://prove2.me/theorems/4f0ae28e-d6a5-56b3-88e1-a0ed3f0eb8bf
-- title:
--   Metric Tools: inf Dist eq zero of mem
-- statement:
--   A point of the set has zero distance to the set.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Distance.lean#L26-L29
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Distance.lean#L26-L29

import Mathlib
import Definitions.hex_4f.hex_65.Def_NRR_Multivalued_Separator_Distance
set_option autoImplicit true
open NRR NRR.MetricTools
variable {Z : Type*} [MetricSpace Z]

theorem NRR.MetricTools.infDist_eq_zero_of_mem
    {S : Set Z} {z : Z} (hz : z ∈ S) :
    Metric.infDist z S = 0 := by sorry
