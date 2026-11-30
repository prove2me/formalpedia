-- Prove2me | Theorems.hex_d7.hex_5b.Thm_addCircle_frontier_arc_subset
-- name    : addCircle_frontier_arc_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:41:01.136828+00:00
-- url     : https://prove2.me/theorems/d75b5ba1-f10e-4549-a088-382cc80b9fd9
-- title:
--   add Circle frontier arc subset: add Circle frontier arc subset
-- statement:
--   The frontier of a closed arc is contained in its two endpoints.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/CircleBlocks.lean#L243-L263
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/CircleBlocks.lean#L243-L263

import Mathlib
import Definitions.hex_49.hex_3b.Def_OneMfld_CircleBlocks
set_option autoImplicit true
open Set
noncomputable section

theorem addCircle_frontier_arc_subset {c d : ℝ} (hcd : c ≤ d) :
    frontier (((↑) : ℝ → AddCircle (1:ℝ)) '' Icc c d) ⊆
      {((c : ℝ) : AddCircle (1:ℝ)), ((d : ℝ) : AddCircle (1:ℝ))} := by sorry
