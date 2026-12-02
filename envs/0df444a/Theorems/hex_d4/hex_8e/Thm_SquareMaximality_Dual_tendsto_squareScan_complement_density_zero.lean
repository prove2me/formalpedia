-- Prove2me | Theorems.hex_d4.hex_8e.Thm_SquareMaximality_Dual_tendsto_squareScan_complement_density_zero
-- name    : SquareMaximality.Dual.tendsto_squareScan_complement_density_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T15:14:25.180985+00:00
-- url     : https://prove2.me/theorems/d48e3632-3d4c-5ffd-a68b-cc348ac8e942
-- title:
--   Dual: tendsto square Scan complement density zero
-- statement:
--   The unmarked complement of the scan family has asymptotic density zero.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulk.lean#L267-L306
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulk.lean#L267-L306

import Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry
import Definitions.hex_52.hex_b1.Def_SquareMaximality_Rectangle_Bulk
import Definitions.hex_9f.hex_60.Def_SquareMaximality_Dual_TappBulk
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Filter
open scoped Topology BigOperators
noncomputable section

theorem SquareMaximality.Dual.tendsto_squareScan_complement_density_zero
    {X Y : ℕ} (hXpos : 0 < X) (hYpos : 0 < Y) :
    Tendsto
      (fun n : ℕ =>
        (((bulkSide X Y n * bulkSide X Y n -
            (bulkSide X Y n - X + 1) *
              (bulkSide X Y n - Y + 1) : ℕ) : ℝ) /
          ((bulkSide X Y n : ℝ) ^ 2)))
      atTop (𝓝 0) := by sorry
