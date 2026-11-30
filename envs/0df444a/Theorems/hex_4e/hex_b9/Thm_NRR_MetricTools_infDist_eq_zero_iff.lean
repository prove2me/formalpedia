-- Prove2me | Theorems.hex_4e.hex_b9.Thm_NRR_MetricTools_infDist_eq_zero_iff
-- name    : NRR.MetricTools.infDist_eq_zero_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:04:27.092239+00:00
-- url     : https://prove2.me/theorems/4eb92d6b-f721-43da-9bf0-261705df7e5f
-- title:
--   Metric Tools: inf Dist eq zero iff
-- statement:
--   For a closed nonempty set, zero distance characterizes membership.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Distance.lean#L39-L43
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Distance.lean#L39-L43

import Mathlib
import Definitions.hex_4f.hex_65.Def_NRR_Multivalued_Separator_Distance
set_option autoImplicit true
open NRR NRR.MetricTools
variable {Z : Type*} [MetricSpace Z]

theorem NRR.MetricTools.infDist_eq_zero_iff
    {S : Set Z} (hSclosed : IsClosed S) (hSne : S.Nonempty)
    {z : Z} :
    Metric.infDist z S = 0 ↔ z ∈ S := by sorry
