-- Prove2me | Theorems.hex_89.hex_ba.Thm_NRR_EMP_powerPartition_isEqualArea
-- name    : NRR.EMP.powerPartition_isEqualArea
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:33:18.762563+00:00
-- url     : https://prove2.me/theorems/89bae81e-24e7-5853-aa80-460a3280913e
-- title:
--   EMP: power Partition is Equal Area
-- statement:
--   **Equal area.** Every piece of the canonical equal‑area power partition has the same area
--   (each equal to the average `K.area / n`), because the underlying normalized weight is an
--   equal‑area weight.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/PartitionFromPowerDiagram.lean#L69-L76
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/PartitionFromPowerDiagram.lean#L69-L76

import Mathlib
import Definitions.hex_27.hex_51.Def_NRR_Partition_ConvexPartition
import Definitions.hex_6c.hex_f1.Def_NRR_PowerDiagram_BodyCellPartition
import Definitions.hex_3c.hex_b7.Def_NRR_EMP_PowerPartitionPieces
import Definitions.hex_97.hex_24.Def_NRR_EMP_PartitionFromPowerDiagram
set_option autoImplicit true
open NRR NRR.Geometry MeasureTheory
open NRR
variable {n : ℕ}

theorem NRR.EMP.powerPartition_isEqualArea
    (K : Geometry.ConvexBody Plane) (s : Config n) (hn : 0 < n) (hK : 0 < K.area) :
    (EMP.powerPartition K s hn hK).IsEqualArea := by sorry
