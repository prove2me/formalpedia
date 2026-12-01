-- Prove2me | Theorems.hex_92.hex_4a.Thm_Panoptic_den_quitar_acierto
-- name    : Panoptic.den_quitar_acierto
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:06:36.585398+00:00
-- url     : https://prove2.me/theorems/924add91-f481-5d84-a631-3545846efc71
-- title:
--   Panoptic: den quitar acierto
-- statement:
--   Si la predicción era **acierto**: `n − 1` y `fn + 1`, el denominador baja `½`.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticQuitar.lean#L27-L29
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/PanopticQuitar.lean#L27-L29

import Mathlib.Tactic
import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Definitions.hex_42.hex_e8.Def_PanopticQuitar
set_option autoImplicit true
open Panoptic

theorem Panoptic.den_quitar_acierto (n fp m : ℕ) :
    den n fp (m + 1) = den (n + 1) fp m - 1 / 2 := by sorry
