-- Prove2me | Theorems.hex_d9.hex_48.Thm_NRR_MetricTools_infDist_pos_of_not_mem
-- name    : NRR.MetricTools.infDist_pos_of_not_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:04:16.271064+00:00
-- url     : https://prove2.me/theorems/d948a89a-d140-576b-b984-c0327c6fd2a8
-- title:
--   Metric Tools: inf Dist pos of not mem
-- statement:
--   Outside a closed nonempty set the distance is strictly positive.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Distance.lean#L32-L36
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Distance.lean#L32-L36

import Mathlib
import Definitions.hex_4f.hex_65.Def_NRR_Multivalued_Separator_Distance
set_option autoImplicit true
open NRR NRR.MetricTools
variable {Z : Type*} [MetricSpace Z]

theorem NRR.MetricTools.infDist_pos_of_not_mem
    {S : Set Z} (hSclosed : IsClosed S) (hSne : S.Nonempty)
    {z : Z} (hz : z ∉ S) :
    0 < Metric.infDist z S := by sorry
