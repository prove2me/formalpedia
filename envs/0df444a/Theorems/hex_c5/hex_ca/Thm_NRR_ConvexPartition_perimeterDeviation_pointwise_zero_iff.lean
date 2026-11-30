-- Prove2me | Theorems.hex_c5.hex_ca.Thm_NRR_ConvexPartition_perimeterDeviation_pointwise_zero_iff
-- name    : NRR.ConvexPartition.perimeterDeviation_pointwise_zero_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:04:21.840485+00:00
-- url     : https://prove2.me/theorems/c5caa6f1-4139-51db-882c-8116a696866a
-- title:
--   Convex Partition: perimeter Deviation pointwise zero iff
-- statement:
--   The perimeter deviation vanishes pointwise iff all pieces have equal perimeter.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Partition/PerimeterVector.lean#L82-L98
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Partition/PerimeterVector.lean#L82-L98

import Definitions.hex_27.hex_51.Def_NRR_Partition_ConvexPartition
import Definitions.hex_e6.hex_2c.Def_NRR_AreaPerimeter
import Definitions.hex_c9.hex_57.Def_NRR_Representation_ZeroSum
import Definitions.hex_2e.hex_aa.Def_NRR_Partition_PerimeterVector
set_option autoImplicit true
open NRR
open NRR.Geometry.ConvexBody
open NRR.ConvexPartition
variable {K : Body} {n : ℕ}

theorem NRR.ConvexPartition.perimeterDeviation_pointwise_zero_iff (P : ConvexPartition K n) (hn : 0 < n) :
    (∀ i, P.perimeterDeviation i = 0) ↔ P.HasEqualPerimeter := by sorry
