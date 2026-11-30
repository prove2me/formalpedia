-- Prove2me | Theorems.hex_59.hex_d1.Thm_addCircle_arc_isOpen
-- name    : addCircle_arc_isOpen
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:40:00.641103+00:00
-- url     : https://prove2.me/theorems/59d12189-f7e5-42f3-8b51-ea2b6d0f48ab
-- title:
--   add Circle arc is Open: add Circle arc is Open
-- statement:
--   The open arc `coe '' Ioo c d` is open in `AddCircle 1`.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/CircleBlocks.lean#L238-L240
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/CircleBlocks.lean#L238-L240

import Mathlib
import Definitions.hex_49.hex_3b.Def_OneMfld_CircleBlocks
set_option autoImplicit true
open Set
noncomputable section

theorem addCircle_arc_isOpen (c d : ℝ) :
    IsOpen (((↑) : ℝ → AddCircle (1:ℝ)) '' Ioo c d) := by sorry
