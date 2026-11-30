-- Prove2me | Theorems.hex_b8.hex_f6.Thm_NRR_TopBottomSeparator_vertical_path_intersects
-- name    : NRR.TopBottomSeparator.vertical_path_intersects
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:56:22.702015+00:00
-- url     : https://prove2.me/theorems/b8f69818-f961-5356-b27e-3f73ac97dd65
-- title:
--   Top Bottom Separator: vertical path intersects
-- statement:
--   The vertical path through `x` meets the carrier.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Fibers.lean#L82-L86
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Fibers.lean#L82-L86

import Definitions.hex_2a.hex_37.Def_NRR_Multivalued_Separator_Basic
import Definitions.hex_43.hex_a3.Def_NRR_Multivalued_Separator_Fibers
set_option autoImplicit true
open NRR
open NRR.TopBottomSeparator
variable {X : Type*} [TopologicalSpace X]

theorem NRR.TopBottomSeparator.vertical_path_intersects
    (S : TopBottomSeparator X) (x : X) :
    (Set.range (SignedInterval.vertical X x) ∩ S.carrier).Nonempty := by sorry
