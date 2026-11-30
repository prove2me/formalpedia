-- Prove2me | Theorems.hex_4e.hex_6c.Thm_isOpen_connectedComponentIn_chart
-- name    : isOpen_connectedComponentIn_chart
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:22:17.625821+00:00
-- url     : https://prove2.me/theorems/4e6ca32b-bf99-5321-b4d8-3fb1357d6a99
-- title:
--   is Open connected Component In chart: is Open connected Component In chart
-- statement:
--   Connected components of an open set contained in a chart source are open, because the
--   model space is locally connected.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Outer.lean#L63-L84
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Outer.lean#L63-L84

import Mathlib
import Definitions.hex_50.hex_63.Def_OneMfld_ClosureOverlap
import Definitions.hex_b5.hex_ad.Def_OneMfld_LocallyConnected
import Definitions.hex_76.hex_84.Def_OneMfld_PartialHomeomorphHelpers
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
import Definitions.hex_56.hex_69.Def_OneMfld_Outer
set_option autoImplicit true
open Set
variable {M : Type*} [TopologicalSpace M]

theorem isOpen_connectedComponentIn_chart
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [LocallyConnectedSpace Y]
    (φ : OpenPartialHomeomorph X Y) {S : Set X} (hS : S ⊆ φ.source)
    (hSo : IsOpen S) (x : X) :
    IsOpen (connectedComponentIn S x) := by sorry
