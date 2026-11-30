-- Prove2me | Theorems.hex_97.hex_95.Thm_P2M_overlap_mono_on__0d397aad9d4a
-- name    : P2M_overlap_mono_on__0d397aad9d4a
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:24:33.680804+00:00
-- url     : https://prove2.me/theorems/9795fd5b-6364-5e27-8f76-328339134023
-- title:
--   P2 M overlap mono on  0d397aad9d4a: P2 M overlap mono on  0d397aad9d4a
-- statement:
--   Mirror component version: with the `p`-end interior to `a.target`, the `w`-end
--   interior to `b.target`, and `p` not in the image of the full overlap, the transition is
--   again increasing.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/TwoComponents.lean#L126-L214
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/TwoComponents.lean#L126-L214

import Mathlib
import Definitions.hex_56.hex_69.Def_OneMfld_Outer
import Definitions.hex_7b.hex_f0.Def_OneMfld_TransitionMono
import Definitions.hex_aa.hex_7f.Def_OneMfld_GlueCore
import Definitions.hex_b8.hex_c8.Def_OneMfld_TwoComponents
set_option autoImplicit true
open Set Filter Topology
variable {M : Type*} [TopologicalSpace M]

theorem P2M_overlap_mono_on__0d397aad9d4a [T2Space M] (a b : OpenPartialHomeomorph M NNReal)
    {W : Set M} (hW : W ⊆ a.source ∩ b.source)
    {p r q w : NNReal}
    (ha : a '' W = Ioo p r)
    (hb : b '' W = Ioo q w)
    (hp : p ∈ a.target) (hw : w ∈ b.target)
    (hpS : p ∉ a '' (a.source ∩ b.source)) :
    ∀ x ∈ W, ∀ y ∈ W, a x < a y → b x < b y := by sorry

alias «overlap_mono_on'» := P2M_overlap_mono_on__0d397aad9d4a
