-- Prove2me | Theorems.hex_51.hex_f1.Thm_Panoptic_den_quitar_fallo
-- name    : Panoptic.den_quitar_fallo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:06:46.429161+00:00
-- url     : https://prove2.me/theorems/51f10891-f0a0-542b-91dd-d6a17794fcb8
-- title:
--   Panoptic: den quitar fallo
-- statement:
--   Si la predicción era **fallo**: `fp − 1`, el denominador baja `½`.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticQuitar.lean#L32-L34
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticQuitar.lean#L32-L34

import Mathlib.Tactic
import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Definitions.hex_42.hex_e8.Def_PanopticQuitar
set_option autoImplicit true
open Panoptic

theorem Panoptic.den_quitar_fallo (n fp m : ℕ) :
    den n fp m = den n (fp + 1) m - 1 / 2 := by sorry
