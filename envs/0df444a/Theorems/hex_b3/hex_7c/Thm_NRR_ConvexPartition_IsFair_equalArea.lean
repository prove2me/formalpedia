-- Prove2me | Theorems.hex_b3.hex_7c.Thm_NRR_ConvexPartition_IsFair_equalArea
-- name    : NRR.ConvexPartition.IsFair.equalArea
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:38:52.659791+00:00
-- url     : https://prove2.me/theorems/b37c1af2-5ff9-53ac-9699-4e67a9b90dd0
-- title:
--   Is Fair: equal Area
-- statement:
--   A fair partition has all pieces of equal area.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/FairPartition/Predicates.lean#L44-L44
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/FairPartition/Predicates.lean#L44-L44

import Definitions.hex_27.hex_51.Def_NRR_Partition_ConvexPartition
import Definitions.hex_2e.hex_aa.Def_NRR_Partition_PerimeterVector
import Definitions.hex_59.hex_b1.Def_NRR_FairPartition_Predicates
set_option autoImplicit true
open NRR
open NRR.ConvexPartition
variable {K : Body} {n : ℕ}

theorem NRR.ConvexPartition.IsFair.equalArea {P : ConvexPartition K n} (h : P.IsFair) : P.IsEqualArea := by sorry
