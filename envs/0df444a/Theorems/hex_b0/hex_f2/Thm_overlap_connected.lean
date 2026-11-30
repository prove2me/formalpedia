-- Prove2me | Theorems.hex_b0.hex_f2.Thm_overlap_connected
-- name    : overlap_connected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:24:38.902491+00:00
-- url     : https://prove2.me/theorems/b0f2049d-4f74-428b-93c6-c162ebef6df4
-- title:
--   overlap connected: overlap connected
-- statement:
--   The overlap of a boundary chart `U` (target `Iio v`) with any other chart is
--   connected: every component's `U`-image is an upper end-segment of `Iio v`, and two upper
--   end-segments intersect, so there is only one component.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/GlueCore.lean#L37-L70
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/GlueCore.lean#L37-L70

import Mathlib
import Definitions.hex_56.hex_69.Def_OneMfld_Outer
import Definitions.hex_7b.hex_f0.Def_OneMfld_TransitionMono
import Definitions.hex_aa.hex_7f.Def_OneMfld_GlueCore
set_option autoImplicit true
open Set Filter Topology
variable {M : Type*} [TopologicalSpace M]

theorem overlap_connected [T2Space M]
    (U V : OpenPartialHomeomorph M NNReal) {v : NNReal}
    (hUt : U.target = Iio v)
    (hV : IsConnected V.source)
    (hUV : (U.source \ V.source).Nonempty)
    (hVU : (V.source \ U.source).Nonempty)
    (hne : (U.source ∩ V.source).Nonempty) :
    IsConnected (U.source ∩ V.source) := by sorry
