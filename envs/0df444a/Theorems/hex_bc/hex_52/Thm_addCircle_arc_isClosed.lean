-- Prove2me | Theorems.hex_bc.hex_52.Thm_addCircle_arc_isClosed
-- name    : addCircle_arc_isClosed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:39:50.929302+00:00
-- url     : https://prove2.me/theorems/bc52c73d-c621-4868-a6fb-c452efbbc7d6
-- title:
--   add Circle arc is Closed: add Circle arc is Closed
-- statement:
--   The closed arc `coe '' Icc c d` is closed in `AddCircle 1`.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/CircleBlocks.lean#L232-L235
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/CircleBlocks.lean#L232-L235

import Mathlib
import Definitions.hex_49.hex_3b.Def_OneMfld_CircleBlocks
set_option autoImplicit true
open Set
noncomputable section

theorem addCircle_arc_isClosed (c d : ℝ) :
    IsClosed (((↑) : ℝ → AddCircle (1:ℝ)) '' Icc c d) := by sorry
