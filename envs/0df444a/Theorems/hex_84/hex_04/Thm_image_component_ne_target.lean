-- Prove2me | Theorems.hex_84.hex_04.Thm_image_component_ne_target
-- name    : image_component_ne_target
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:23:57.116739+00:00
-- url     : https://prove2.me/theorems/84049a75-0aa5-5690-8bb5-d760aee87473
-- title:
--   image component ne target: image component ne target
-- statement:
--   The image under `U` of a component of the overlap is not all of `U.target`
--   (because `U.source` is not contained in `V.source`).
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Outer.lean#L111-L125
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Outer.lean#L111-L125

import Mathlib
import Definitions.hex_50.hex_63.Def_OneMfld_ClosureOverlap
import Definitions.hex_b5.hex_ad.Def_OneMfld_LocallyConnected
import Definitions.hex_76.hex_84.Def_OneMfld_PartialHomeomorphHelpers
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
import Definitions.hex_56.hex_69.Def_OneMfld_Outer
set_option autoImplicit true
open Set
variable {M : Type*} [TopologicalSpace M]
set_option linter.unusedVariables false

theorem image_component_ne_target
    (U V : OpenPartialHomeomorph M NNReal)
    (hUV : (U.source \ V.source).Nonempty)
    {x : M} (hx : x ∈ U.source ∩ V.source) :
    U '' connectedComponentIn (U.source ∩ V.source) x ≠ U.target := by sorry
