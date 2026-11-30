-- Prove2me | Theorems.hex_b6.hex_16.Thm_HChart_connected_source
-- name    : HChart.connected_source
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:31:09.001788+00:00
-- url     : https://prove2.me/theorems/b6160cf8-dd57-4e49-a9da-a4c5c4f7b019
-- title:
--   HChart: connected source
-- statement:
--   The HChart construction uses the connected source property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Charts.lean#L73-L79
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Charts.lean#L73-L79

import Mathlib
import Definitions.hex_76.hex_84.Def_OneMfld_PartialHomeomorphHelpers
import Definitions.hex_b4.hex_cd.Def_OneMfld_Charts
set_option autoImplicit true
variable
  {M : Type*}
  [TopologicalSpace M]

theorem HChart.connected_source (a : HChart M) (h : a.source.Nonempty) :
    IsConnected a.source := by sorry
