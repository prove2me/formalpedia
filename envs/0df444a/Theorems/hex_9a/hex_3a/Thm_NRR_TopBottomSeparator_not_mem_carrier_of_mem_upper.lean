-- Prove2me | Theorems.hex_9a.hex_3a.Thm_NRR_TopBottomSeparator_not_mem_carrier_of_mem_upper
-- name    : NRR.TopBottomSeparator.not_mem_carrier_of_mem_upper
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:52:36.626503+00:00
-- url     : https://prove2.me/theorems/9a3a4852-21ce-5ca3-a655-07e5f6a854bb
-- title:
--   Top Bottom Separator: not mem carrier of mem upper
-- statement:
--   A point of the upper region is not in the carrier.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Basic.lean#L86-L90
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Basic.lean#L86-L90

import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Definitions.hex_2a.hex_37.Def_NRR_Multivalued_Separator_Basic
set_option autoImplicit true
open NRR
open NRR.TopBottomSeparator
variable {X : Type*} [TopologicalSpace X]

theorem NRR.TopBottomSeparator.not_mem_carrier_of_mem_upper
    (S : TopBottomSeparator X) {z}
    (hz : z ∈ S.upper) :
    z ∉ S.carrier := by sorry
