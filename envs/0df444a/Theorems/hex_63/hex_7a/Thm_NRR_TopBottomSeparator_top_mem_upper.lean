-- Prove2me | Theorems.hex_63.hex_7a.Thm_NRR_TopBottomSeparator_top_mem_upper
-- name    : NRR.TopBottomSeparator.top_mem_upper
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:52:16.900199+00:00
-- url     : https://prove2.me/theorems/637a4e14-a830-50bf-87bb-a64a19a29c60
-- title:
--   Top Bottom Separator: top mem upper
-- statement:
--   The top boundary point at `x` lies in the upper region.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Basic.lean#L122-L125
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Basic.lean#L122-L125

import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Definitions.hex_2a.hex_37.Def_NRR_Multivalued_Separator_Basic
set_option autoImplicit true
open NRR
open NRR.TopBottomSeparator
variable {X : Type*} [TopologicalSpace X]

theorem NRR.TopBottomSeparator.top_mem_upper
    (S : TopBottomSeparator X) (x : X) :
    (x, SignedInterval.right) ∈ S.upper := by sorry
