-- Prove2me | Theorems.hex_c9.hex_4b.Thm_NRR_ConvexPartition_IsFair_equalPerimeter
-- name    : NRR.ConvexPartition.IsFair.equalPerimeter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:41:31.011953+00:00
-- url     : https://prove2.me/theorems/c94bcfb3-c4af-447b-9fac-e4ab5522d57f
-- title:
--   Is Fair: equal Perimeter
-- statement:
--   A fair partition has all pieces of equal perimeter.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/FairPartition/Predicates.lean#L47-L48
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/FairPartition/Predicates.lean#L47-L48

import Definitions.hex_27.hex_51.Def_NRR_Partition_ConvexPartition
import Definitions.hex_2e.hex_aa.Def_NRR_Partition_PerimeterVector
import Definitions.hex_59.hex_b1.Def_NRR_FairPartition_Predicates
set_option autoImplicit true
open NRR
open NRR.ConvexPartition
variable {K : Body} {n : ℕ}

theorem NRR.ConvexPartition.IsFair.equalPerimeter {P : ConvexPartition K n} (h : P.IsFair) :
    P.HasEqualPerimeter := by sorry
