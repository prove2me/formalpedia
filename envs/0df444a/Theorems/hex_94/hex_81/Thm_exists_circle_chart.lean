-- Prove2me | Theorems.hex_94.hex_81.Thm_exists_circle_chart
-- name    : exists_circle_chart
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:25:34.078418+00:00
-- url     : https://prove2.me/theorems/94814f2d-5555-4cf9-b64c-0dcdfc92b104
-- title:
--   exists circle chart: exists circle chart
-- statement:
--   **The circle chart.** Two O-charts with `Overlap` and a disconnected overlap glue to
--   a chart of `M` onto the whole of `AddCircle 1`.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/CircleGlue.lean#L838-L848
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/CircleGlue.lean#L838-L848

import Mathlib
import Definitions.hex_b4.hex_cd.Def_OneMfld_Charts
import Definitions.hex_24.hex_dd.Def_OneMfld_Normalize
import Definitions.hex_38.hex_2c.Def_OneMfld_GlueBlocks
import Definitions.hex_b8.hex_c8.Def_OneMfld_TwoComponents
import Definitions.hex_49.hex_3b.Def_OneMfld_CircleBlocks
import Definitions.hex_da.hex_19.Def_OneMfld_CircleGlue
set_option autoImplicit true
open Set

theorem exists_circle_chart {M : Type*} [TopologicalSpace M] [T2Space M]
    (a b : OChart M) (h : Overlap a.source b.source)
    (hdisc : ¬ IsConnected (a.source ∩ b.source)) :
    ∃ f : OpenPartialHomeomorph M (AddCircle (1:ℝ)),
      f.source = a.source ∪ b.source ∧ f.target = univ := by sorry
