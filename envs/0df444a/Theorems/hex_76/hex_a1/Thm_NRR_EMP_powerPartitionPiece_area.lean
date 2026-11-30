-- Prove2me | Theorems.hex_76.hex_a1.Thm_NRR_EMP_powerPartitionPiece_area
-- name    : NRR.EMP.powerPartitionPiece_area
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:33:12.298965+00:00
-- url     : https://prove2.me/theorems/76a1fd4e-c93d-5002-b76f-b8a37797b35f
-- title:
--   EMP: power Partition Piece area
-- statement:
--   The area of the equal‑area power‑cell piece equals the set‑level `bodyCellArea` of the
--   normalized weight.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/PowerPartitionPieces.lean#L59-L64
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/PowerPartitionPieces.lean#L59-L64

import Mathlib
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_5b.hex_c0.Def_NRR_EMP_NormalizedWeightSelection
import Definitions.hex_a3.hex_59.Def_NRR_EMP_PowerCellPositiveArea
import Definitions.hex_3c.hex_b7.Def_NRR_EMP_PowerPartitionPieces
set_option autoImplicit true
open NRR NRR.Geometry MeasureTheory
open NRR
variable {n : ℕ}

theorem NRR.EMP.powerPartitionPiece_area
    (K : Geometry.ConvexBody Plane) (s : Config n) (hn : 0 < n)
    (hK : 0 < K.area) (i : Fin n) :
    (EMP.powerPartitionPiece K s hn hK i).area =
      PowerDiagram.bodyCellArea K s.pts
        (EMP.normalizedWeight K s.pts hn s.injective_pts) i := by sorry
