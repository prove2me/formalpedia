-- Prove2me | Theorems.hex_69.hex_1e.Thm_NRR_EMP_weightSum_add_const
-- name    : NRR.EMP.weightSum_add_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:04:47.131057+00:00
-- url     : https://prove2.me/theorems/691e6613-c726-4c53-9c5b-cb9de01ad581
-- title:
--   EMP: weight Sum add const
-- statement:
--   Adding a constant `c` to every weight increases the total by `n * c`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/WeightSpace.lean#L68-L73
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/WeightSpace.lean#L68-L73

import Mathlib
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
set_option autoImplicit true
open NRR
variable {n : ℕ}
open NRR.EMP

theorem NRR.EMP.weightSum_add_const
    (w : Fin n → ℝ) (c : ℝ) :
    EMP.weightSum (fun i => w i + c) =
      EMP.weightSum w + n * c := by sorry
