-- Prove2me | Theorems.hex_7b.hex_1c.Thm_NRR_TopBottomSeparator_mem_lower_iff_not_mem_upper_of_not_mem
-- name    : NRR.TopBottomSeparator.mem_lower_iff_not_mem_upper_of_not_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:54:11.220842+00:00
-- url     : https://prove2.me/theorems/7b1c2340-cd90-549d-8c39-1a18e619f1bc
-- title:
--   Top Bottom Separator: mem lower iff not mem upper of not mem
-- statement:
--   For a point outside the carrier, being in the lower region is equivalent to not being in the
--   upper region.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Basic.lean#L103-L113
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Basic.lean#L103-L113

import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Definitions.hex_2a.hex_37.Def_NRR_Multivalued_Separator_Basic
set_option autoImplicit true
open NRR
open NRR.TopBottomSeparator
variable {X : Type*} [TopologicalSpace X]

theorem NRR.TopBottomSeparator.mem_lower_iff_not_mem_upper_of_not_mem
    (S : TopBottomSeparator X) {z}
    (hz : z ∉ S.carrier) :
    (z ∈ S.lower ↔ z ∉ S.upper) := by sorry
