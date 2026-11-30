-- Prove2me | Theorems.hex_57.hex_97.Thm_addCircle_arc_union_covers
-- name    : addCircle_arc_union_covers
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:41:12.394215+00:00
-- url     : https://prove2.me/theorems/57976e8d-ffae-4d27-8246-b2aa2f51bbf7
-- title:
--   add Circle arc union covers: add Circle arc union covers
-- statement:
--   A closed arc and the complementary open arc cover the circle.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/CircleBlocks.lean#L266-L283
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/CircleBlocks.lean#L266-L283

import Mathlib
import Definitions.hex_49.hex_3b.Def_OneMfld_CircleBlocks
set_option autoImplicit true
open Set
noncomputable section

theorem addCircle_arc_union_covers {c d : ℝ} (hcd : c ≤ d) (hlen : d < c + 1) :
    (((↑) : ℝ → AddCircle (1:ℝ)) '' Icc c d) ∪
      (((↑) : ℝ → AddCircle (1:ℝ)) '' Ioo d (c + 1)) = univ := by sorry
