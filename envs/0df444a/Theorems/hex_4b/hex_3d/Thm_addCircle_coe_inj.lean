-- Prove2me | Theorems.hex_4b.hex_3d.Thm_addCircle_coe_inj
-- name    : addCircle_coe_inj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:40:33.654133+00:00
-- url     : https://prove2.me/theorems/4b3d0be9-03c6-5964-8388-7fbc51dc829c
-- title:
--   add Circle coe inj: add Circle coe inj
-- statement:
--   Two reals with the same image in `AddCircle 1` and distance less than `1` are
--   equal.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/CircleBlocks.lean#L213-L224
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/CircleBlocks.lean#L213-L224

import Mathlib
import Definitions.hex_49.hex_3b.Def_OneMfld_CircleBlocks
set_option autoImplicit true
open Set
noncomputable section

theorem addCircle_coe_inj {x y : ℝ} (h : (x : AddCircle (1:ℝ)) = (y : AddCircle (1:ℝ)))
    (hxy : |x - y| < 1) : x = y := by sorry
