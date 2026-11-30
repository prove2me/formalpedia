-- Prove2me | Theorems.hex_b3.hex_a8.Thm_reflect_image_Ioo_lower
-- name    : reflect_image_Ioo_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:39:03.828283+00:00
-- url     : https://prove2.me/theorems/b3a87402-07d8-5a28-b9bb-62875f840eb2
-- title:
--   reflect image Ioo lower: reflect image Ioo lower
-- statement:
--   Reflection `y ↦ 1 - y` sends the lower end-segment `Ioo 0 q ⊆ ℝ≥0` (for `q ≤ 1`) to
--   the upper end-segment `Ioo (1-q) 1`.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/GlueBlocks.lean#L196-L205
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/GlueBlocks.lean#L196-L205

import Mathlib
import Definitions.hex_6a.hex_48.Def_OneMfld_UnitInterval
import Definitions.hex_38.hex_2c.Def_OneMfld_GlueBlocks
set_option autoImplicit true
open Set Topology
noncomputable section

theorem reflect_image_Ioo_lower {q : NNReal} (_hq0 : 0 < q) (hq1 : q ≤ 1) :
    (fun y : NNReal => 1 - y) '' Ioo 0 q = Ioo (1 - q) 1 := by sorry
