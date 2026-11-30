-- Prove2me | Theorems.hex_b2.hex_e0.Thm_NRR_TopBottomSeparator_not_mem_carrier_of_mem_lower
-- name    : NRR.TopBottomSeparator.not_mem_carrier_of_mem_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:52:35.235652+00:00
-- url     : https://prove2.me/theorems/b2e0e026-cd6b-545b-82ac-db31dca9f481
-- title:
--   Top Bottom Separator: not mem carrier of mem lower
-- statement:
--   A point of the lower region is not in the carrier.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Basic.lean#L79-L83
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Basic.lean#L79-L83

import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Definitions.hex_2a.hex_37.Def_NRR_Multivalued_Separator_Basic
set_option autoImplicit true
open NRR
open NRR.TopBottomSeparator
variable {X : Type*} [TopologicalSpace X]

theorem NRR.TopBottomSeparator.not_mem_carrier_of_mem_lower
    (S : TopBottomSeparator X) {z}
    (hz : z ∈ S.lower) :
    z ∉ S.carrier := by sorry
