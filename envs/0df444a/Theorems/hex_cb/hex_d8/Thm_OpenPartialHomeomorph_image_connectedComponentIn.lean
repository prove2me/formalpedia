-- Prove2me | Theorems.hex_cb.hex_d8.Thm_OpenPartialHomeomorph_image_connectedComponentIn
-- name    : OpenPartialHomeomorph.image_connectedComponentIn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:23:49.519954+00:00
-- url     : https://prove2.me/theorems/cbd84064-190d-541a-9dee-c6ceae707321
-- title:
--   Open Partial Homeomorph: image connected Component In
-- statement:
--   A partial homeomorphism maps the connected component of `x` in a subset `S` of its
--   source onto the connected component of `φ x` in `φ '' S`.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Outer.lean#L26-L59
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Outer.lean#L26-L59

import Mathlib
import Definitions.hex_50.hex_63.Def_OneMfld_ClosureOverlap
import Definitions.hex_b5.hex_ad.Def_OneMfld_LocallyConnected
import Definitions.hex_76.hex_84.Def_OneMfld_PartialHomeomorphHelpers
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
import Definitions.hex_56.hex_69.Def_OneMfld_Outer
set_option autoImplicit true
open Set
variable {M : Type*} [TopologicalSpace M]

theorem OpenPartialHomeomorph.image_connectedComponentIn
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : OpenPartialHomeomorph X Y) {S : Set X} (hS : S ⊆ φ.source)
    {x : X} (hx : x ∈ S) :
    φ '' connectedComponentIn S x = connectedComponentIn (φ '' S) (φ x) := by sorry
