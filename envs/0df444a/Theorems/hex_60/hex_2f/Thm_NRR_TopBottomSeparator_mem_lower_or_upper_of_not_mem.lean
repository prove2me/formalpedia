-- Prove2me | Theorems.hex_60.hex_2f.Thm_NRR_TopBottomSeparator_mem_lower_or_upper_of_not_mem
-- name    : NRR.TopBottomSeparator.mem_lower_or_upper_of_not_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:52:06.922479+00:00
-- url     : https://prove2.me/theorems/602fc9c2-29b8-5239-b36c-f838dc5c2969
-- title:
--   Top Bottom Separator: mem lower or upper of not mem
-- statement:
--   A point outside the carrier lies in the lower or the upper region.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Basic.lean#L93-L99
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Basic.lean#L93-L99

import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Definitions.hex_2a.hex_37.Def_NRR_Multivalued_Separator_Basic
set_option autoImplicit true
open NRR
open NRR.TopBottomSeparator
variable {X : Type*} [TopologicalSpace X]

theorem NRR.TopBottomSeparator.mem_lower_or_upper_of_not_mem
    (S : TopBottomSeparator X) {z}
    (hz : z ∉ S.carrier) :
    z ∈ S.lower ∨ z ∈ S.upper := by sorry
