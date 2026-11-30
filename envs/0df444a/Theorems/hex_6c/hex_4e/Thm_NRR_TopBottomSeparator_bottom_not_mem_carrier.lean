-- Prove2me | Theorems.hex_6c.hex_4e.Thm_NRR_TopBottomSeparator_bottom_not_mem_carrier
-- name    : NRR.TopBottomSeparator.bottom_not_mem_carrier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:54:12.316235+00:00
-- url     : https://prove2.me/theorems/6c4ea022-eb0c-5505-a69a-3af97396e33c
-- title:
--   Top Bottom Separator: bottom not mem carrier
-- statement:
--   The bottom boundary point at `x` is not in the carrier.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Basic.lean#L128-L131
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Basic.lean#L128-L131

import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Definitions.hex_2a.hex_37.Def_NRR_Multivalued_Separator_Basic
set_option autoImplicit true
open NRR
open NRR.TopBottomSeparator
variable {X : Type*} [TopologicalSpace X]

theorem NRR.TopBottomSeparator.bottom_not_mem_carrier
    (S : TopBottomSeparator X) (x : X) :
    (x, SignedInterval.left) ∉ S.carrier := by sorry
