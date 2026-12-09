-- Prove2me | Theorems.hex_d3.hex_db.Thm_Noba2021_Bridges_runningOverrunCompensation
-- name    : Noba2021.Bridges.runningOverrunCompensation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:04:28.0924+00:00
-- url     : https://prove2.me/theorems/d3dbfafa-582b-5f3d-83dd-22ada4f77362
-- title:
--   Positive clipping commutes with the bounded running overrun supremum
-- statement:
--   Compare each running value with the supremum and recover the same inequality in the opposite direction.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open Set Kyprianou.Ch08.StorageV2.DeterministicConstruction
set_option autoImplicit false

theorem Noba2021.Bridges.runningOverrunCompensation (h : ℝ → ℝ) (t g : ℝ) (hb : BddAbove (h '' Iic t)) :
    rsup (fun s => max 0 (h s-g)) t = max 0 (rsup h t-g) := by sorry
