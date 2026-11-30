-- Prove2me | Theorems.hex_6f.hex_d4.Thm_overlap_mono
-- name    : overlap_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:24:41.516254+00:00
-- url     : https://prove2.me/theorems/6fd4e2e1-b6f5-4f91-b9d7-91c6184d2c7e
-- title:
--   overlap mono: overlap mono
-- statement:
--   **End-matching, increasing case.** Suppose the overlap `S = a.source ∩ b.source` has
--   image `Ioo p r` in chart `a` and `Ioo q w` in chart `b`, where the `r`-end is interior to
--   `a.target` and the `q`-end is interior to `b.target`. Then the transition is increasing:
--   `a x < a y → b x < b y` on `S`. (If it were decreasing, the overlap would accumulate at
--   both `a.symm r` and `b.symm q` along the same filter, forcing them equal — but then that
--   point would lie in `S`, putting `r` in `Ioo p r`.)
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/GlueCore.lean#L78-L168
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/GlueCore.lean#L78-L168

import Mathlib
import Definitions.hex_56.hex_69.Def_OneMfld_Outer
import Definitions.hex_7b.hex_f0.Def_OneMfld_TransitionMono
import Definitions.hex_aa.hex_7f.Def_OneMfld_GlueCore
set_option autoImplicit true
open Set Filter Topology
variable {M : Type*} [TopologicalSpace M]

theorem overlap_mono [T2Space M] (a b : OpenPartialHomeomorph M NNReal)
    {p r q w : NNReal}
    (ha : a '' (a.source ∩ b.source) = Ioo p r)
    (hb : b '' (a.source ∩ b.source) = Ioo q w)
    (hr : r ∈ a.target) (hq : q ∈ b.target) :
    ∀ x ∈ a.source ∩ b.source, ∀ y ∈ a.source ∩ b.source,
      a x < a y → b x < b y := by sorry
