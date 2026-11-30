-- Prove2me | Theorems.hex_c6.hex_cd.Thm_strictMonoOn_or_strictAntiOn_of_injOn_Ioo
-- name    : strictMonoOn_or_strictAntiOn_of_injOn_Ioo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:37:49.057679+00:00
-- url     : https://prove2.me/theorems/c6cda231-c631-5a66-862c-b15d5300e3c5
-- title:
--   strict Mono On or strict Anti On of inj On Ioo: strict Mono On or strict Anti On of inj On Ioo
-- statement:
--   A continuous injective function on an open interval of `ℝ≥0` is strictly monotone or
--   strictly antitone there.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/TransitionMono.lean#L15-L22
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/TransitionMono.lean#L15-L22

import Mathlib
import Definitions.hex_7b.hex_f0.Def_OneMfld_TransitionMono
set_option autoImplicit true
open Set Filter Topology

theorem strictMonoOn_or_strictAntiOn_of_injOn_Ioo {p v : NNReal}
    {f : NNReal → NNReal} (hc : ContinuousOn f (Ioo p v)) (hi : InjOn f (Ioo p v)) :
    StrictMonoOn f (Ioo p v) ∨ StrictAntiOn f (Ioo p v) := by sorry
