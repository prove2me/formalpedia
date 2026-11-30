-- Prove2me | Theorems.hex_76.hex_04.Thm_glue_hh_ui
-- name    : glue_hh_ui
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:24:57.054874+00:00
-- url     : https://prove2.me/theorems/760454d4-733a-5ea6-ab36-ffd1077a1b7b
-- title:
--   glue hh ui: glue hh ui
-- statement:
--   **Unit-interval gluing.** Two boundary charts (targets `Iio 1`) whose overlap is an
--   upper end-segment in each glue to a chart of `M` onto the whole unit interval, with
--   source `a.source ∪ b.source`.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/GlueUI.lean#L22-L303
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/GlueUI.lean#L22-L303

import Mathlib
import Definitions.hex_aa.hex_7f.Def_OneMfld_GlueCore
import Definitions.hex_38.hex_2c.Def_OneMfld_GlueBlocks
import Definitions.hex_e0.hex_1e.Def_OneMfld_GlueUI
set_option autoImplicit true
open Set

theorem glue_hh_ui {M : Type*} [TopologicalSpace M] [T2Space M]
    (a b : OpenPartialHomeomorph M NNReal)
    (hat : a.target = Iio 1) (hbt : b.target = Iio 1)
    {p q : NNReal}
    (ha : a '' (a.source ∩ b.source) = Ioo p 1) (hp : p < 1)
    (hb : b '' (a.source ∩ b.source) = Ioo q 1) :
    ∃ f : OpenPartialHomeomorph M UnitInterval,
      f.source = a.source ∪ b.source ∧ f.target = univ := by sorry
