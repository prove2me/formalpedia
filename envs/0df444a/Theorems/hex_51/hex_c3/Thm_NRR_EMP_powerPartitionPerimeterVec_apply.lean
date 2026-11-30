-- Prove2me | Theorems.hex_51.hex_c3.Thm_NRR_EMP_powerPartitionPerimeterVec_apply
-- name    : NRR.EMP.powerPartitionPerimeterVec_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:34:08.894938+00:00
-- url     : https://prove2.me/theorems/51c3105c-91a5-58d5-ac0c-9165bb079903
-- title:
--   EMP: power Partition Perimeter Vec apply
-- statement:
--   The `i`-th entry of the power-partition perimeter vector is the perimeter of its `i`-th
--   piece.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/PowerPartitionPerimeter.lean#L53-L56
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/PowerPartitionPerimeter.lean#L53-L56

import Definitions.hex_97.hex_24.Def_NRR_EMP_PartitionFromPowerDiagram
import Definitions.hex_2e.hex_aa.Def_NRR_Partition_PerimeterVector
import Definitions.hex_f3.hex_3c.Def_NRR_EMP_PowerPartitionPerimeter
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}

theorem NRR.EMP.powerPartitionPerimeterVec_apply
    (K : Geometry.ConvexBody Plane) (s : Config n) (hn : 0 < n) (hK : 0 < K.area) (i : Fin n) :
    EMP.powerPartitionPerimeterVec K s hn hK i =
      perimeter ((EMP.powerPartition K s hn hK).piece i) := by sorry

attribute [defeq] NRR.EMP.powerPartitionPerimeterVec_apply
