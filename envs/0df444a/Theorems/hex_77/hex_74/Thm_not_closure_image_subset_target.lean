-- Prove2me | Theorems.hex_77.hex_74.Thm_not_closure_image_subset_target
-- name    : not_closure_image_subset_target
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:22:39.611737+00:00
-- url     : https://prove2.me/theorems/7774e84d-3736-57e0-82bc-d955172a3464
-- title:
--   not closure image subset target: not closure image subset target
-- statement:
--   The heart of the outer-overlap argument: the closure (in `ℝ≥0`) of the image of an
--   overlap component cannot stay inside the (bounded) chart target. Otherwise the
--   component's closure in `M` would be a subset of the compact set
--   `U.symm '' closure (U '' W)` inside `U.source` — but by `nonempty_closure_inter_diff`
--   the component's closure must reach a point of `V.source` outside the component, and any
--   such point trapped in `U.source ∩ V.source` would belong to the component after all.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Outer.lean#L133-L173
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Outer.lean#L133-L173

import Mathlib
import Definitions.hex_50.hex_63.Def_OneMfld_ClosureOverlap
import Definitions.hex_b5.hex_ad.Def_OneMfld_LocallyConnected
import Definitions.hex_76.hex_84.Def_OneMfld_PartialHomeomorphHelpers
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
import Definitions.hex_56.hex_69.Def_OneMfld_Outer
set_option autoImplicit true
open Set
variable {M : Type*} [TopologicalSpace M]

theorem not_closure_image_subset_target [T2Space M]
    (U V : OpenPartialHomeomorph M NNReal)
    (hUb : Bornology.IsBounded U.target)
    (hV : IsConnected V.source)
    (hVU : (V.source \ U.source).Nonempty)
    {x : M} (hx : x ∈ U.source ∩ V.source) :
    ¬ closure (U '' connectedComponentIn (U.source ∩ V.source) x) ⊆ U.target := by sorry
