-- Prove2me | Theorems.hex_cb.hex_34.Thm_overlap_component_outer_Iio
-- name    : overlap_component_outer_Iio
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:22:56.816859+00:00
-- url     : https://prove2.me/theorems/cb34e6ff-43a2-49ce-82ac-7473227bff91
-- title:
--   overlap component outer Iio: overlap component outer Iio
-- statement:
--   **Outer-overlap lemma, boundary-chart case.** If `U` has target `Iio v` and overlaps
--   `V` (neither source containing the other), the image under `U` of any connected component
--   of the overlap is an upper end-segment `Ioo p v`.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Outer.lean#L290-L325
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Outer.lean#L290-L325

import Mathlib
import Definitions.hex_50.hex_63.Def_OneMfld_ClosureOverlap
import Definitions.hex_b5.hex_ad.Def_OneMfld_LocallyConnected
import Definitions.hex_76.hex_84.Def_OneMfld_PartialHomeomorphHelpers
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
import Definitions.hex_56.hex_69.Def_OneMfld_Outer
set_option autoImplicit true
open Set
variable {M : Type*} [TopologicalSpace M]

theorem overlap_component_outer_Iio [T2Space M]
    (U V : OpenPartialHomeomorph M NNReal) {v : NNReal}
    (hUt : U.target = Iio v)
    (hV : IsConnected V.source)
    (hUV : (U.source \ V.source).Nonempty)
    (hVU : (V.source \ U.source).Nonempty)
    {x : M} (hx : x ∈ U.source ∩ V.source) :
    ∃ p, p < v ∧ U '' connectedComponentIn (U.source ∩ V.source) x = Ioo p v := by sorry
